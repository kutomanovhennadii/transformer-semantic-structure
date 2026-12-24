/- Helper lemmas of Section 4.3: pointwise nonlinear maps in the character laws (Theorem 366,
items 4 and 5). -/
import LTIntRelease.Chapter04.Section03.Lemmas.Characters

namespace LTIntRelease.LTInt.Ch4
noncomputable section

section IndexVectors
variable {n : ℕ}

theorem indexVector_injective :
    Function.Injective (indexVector : Finset (Fin n) → Fin n → ZMod 2) := by
  intro I K h
  ext i
  have := congrFun h i
  unfold indexVector at this
  by_cases hI : i ∈ I <;> by_cases hK : i ∈ K <;> simp_all

theorem indexVector_symmDiff (I K : Finset (Fin n)) :
    indexVector (symmDiff I K) = indexVector I + indexVector K := by
  funext i
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hI : i ∈ I <;> by_cases hK : i ∈ K <;>
    simp [indexVector, Finset.mem_symmDiff, hI, hK, h11]

theorem indexVector_empty : indexVector (∅ : Finset (Fin n)) = 0 := by
  funext i
  simp [indexVector]

theorem indexVector_eq_sum (J : Finset (Fin n)) :
    indexVector J = ∑ i ∈ J, Pi.single i (1 : ZMod 2) := by
  funext j
  simp [indexVector, Finset.sum_apply, Pi.single_apply]

theorem character_signOf (b : Fin n → ZMod 2) (J : Finset (Fin n)) :
    character J (fun i => if b i = 0 then (1 : ℤˣ) else -1) =
      if ∑ i ∈ J, b i = 0 then 1 else -1 := by
  induction J using Finset.induction_on with
  | empty => simp [character]
  | insert a J ha ih =>
    have hc : character (insert a J) (fun i => if b i = 0 then (1 : ℤˣ) else -1) =
        (((if b a = 0 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) *
          character J (fun i => if b i = 0 then (1 : ℤˣ) else -1) := by
      unfold character
      rw [Finset.prod_insert ha]
    rw [hc, ih, Finset.sum_insert ha]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 (b a) with h | h <;> rcases h2 (∑ i ∈ J, b i) with h' | h' <;> simp [h, h', h11]

/-- The stabilizing element built from a functional on `𝔽₂ⁿ`: if the index vector of `I` is not in
the span of the index vectors of a set `S`, there is a group element on which all characters of
`S` are trivial and the character of `I` is `-1`. -/
theorem exists_stab_of_not_mem_span (S : Set (Finset (Fin n))) (I : Finset (Fin n))
    (hI : indexVector I ∉ Submodule.span (ZMod 2) (indexVector '' S)) :
    ∃ t : SignGroup n, (∀ J ∈ S, character J t = 1) ∧ character I t = -1 := by
  obtain ⟨lam, hlam, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hI inferInstance
  have hl : ∀ J : Finset (Fin n), lam (indexVector J) = ∑ i ∈ J, lam (Pi.single i 1) := by
    intro J
    rw [indexVector_eq_sum, map_sum]
  refine ⟨fun i => if lam (Pi.single i 1) = 0 then 1 else -1, ?_, ?_⟩
  · intro J hJ
    have h0 : lam (indexVector J) = 0 := by
      have : lam (indexVector J) ∈ (Submodule.span (ZMod 2) (indexVector '' S)).map lam :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨J, hJ, rfl⟩)
      rw [hmap] at this
      exact (Submodule.mem_bot _).1 this
    rw [character_signOf (fun i => lam (Pi.single i 1)) J, ← hl, h0, if_pos rfl]
  · rw [character_signOf (fun i => lam (Pi.single i 1)) I, ← hl, if_neg hlam]

end IndexVectors

section Stability
variable {n : ℕ} {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
  [Module ℝ V'] [AddCommGroup V''] [Module ℝ V'']

theorem character_eq_one_of_stable (Y : SignGroup n → V) (t : SignGroup n)
    (hY : ∀ g, Y (g * t) = Y g) {I : Finset (Fin n)} (hI : I ∈ charSupport Y) :
    character I t = 1 := by
  have e1 : ∑ g, character I (g * t) • Y (g * t) = ∑ g, character I g • Y g :=
    Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun x => rfl)
  have e2 : ∑ g, character I (g * t) • Y (g * t) = character I t • ∑ g, character I g • Y g := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [character_mul, hY g, smul_smul, mul_comm]
  have hsq := character_sq I t
  by_contra hne
  have hm : character I t = -1 := by
    have : (character I t - 1) * (character I t + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hne
    · linarith
  have hcoef : ∑ g, character I g • Y g = -∑ g, character I g • Y g := by
    have h := e1.symm.trans e2
    rwa [hm, neg_one_smul] at h
  have h3 : ∑ g, character I g • Y g + ∑ g, character I g • Y g = 0 := by
    calc ∑ g, character I g • Y g + ∑ g, character I g • Y g
        = -∑ g, character I g • Y g + ∑ g, character I g • Y g := by rw [← hcoef]
      _ = 0 := neg_add_cancel _
  have h0 : ∑ g, character I g • Y g = 0 := by
    rw [← two_smul ℝ] at h3
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  apply hI
  show coefficient Y I = 0
  unfold coefficient
  rw [h0, smul_zero]

theorem table_stab (W : SignGroup n → V) (t : SignGroup n)
    (ht : ∀ J ∈ charSupport W, character J t = 1) (g : SignGroup n) : W (g * t) = W g := by
  rw [← fourier_inversion W (g * t), ← fourier_inversion W g]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  by_cases hJ : J ∈ charSupport W
  · rw [character_mul, ht J hJ, mul_one]
  · rw [coefficient_eq_zero hJ, smul_zero, smul_zero]

theorem charSupport_subset_span (S : Set (Finset (Fin n))) (Y : SignGroup n → V)
    (hY : ∀ t : SignGroup n, (∀ J ∈ S, character J t = 1) → ∀ g, Y (g * t) = Y g) :
    ∀ I ∈ charSupport Y, indexVector I ∈ Submodule.span (ZMod 2) (indexVector '' S) := by
  intro I hI
  by_contra hnm
  obtain ⟨t, ht, hIt⟩ := exists_stab_of_not_mem_span S I hnm
  have := character_eq_one_of_stable Y t (hY t ht) hI
  rw [hIt] at this
  norm_num at this

/-- Item 5 of Theorem 366: the character support of an arbitrary pointwise map. -/
theorem charSupport_nonlinear_span (Φ : V → V' → V'') (W₁ : SignGroup n → V)
    (W₂ : SignGroup n → V') :
    ∀ J₀ ∈ charSupport (fun g => Φ (W₁ g) (W₂ g)),
      indexVector J₀ ∈ Submodule.span (ZMod 2)
        (indexVector '' (charSupport W₁ ∪ charSupport W₂)) := by
  refine charSupport_subset_span _ _ (fun t ht g => ?_)
  show Φ (W₁ (g * t)) (W₂ (g * t)) = Φ (W₁ g) (W₂ g)
  rw [table_stab W₁ t (fun J hJ => ht J (Or.inl hJ)) g,
    table_stab W₂ t (fun J hJ => ht J (Or.inr hJ)) g]

end Stability

section Orbit
variable {n : ℕ} {Chan : Type*} [MulAction (SignGroup n) Chan]
  [MulAction.IsPretransitive (SignGroup n) Chan]

theorem coefficient_stab (W : SignGroup n → (Chan → ℝ)) (hW : ∀ g, W g = permRep n Chan g (W 1))
    (J : Finset (Fin n)) (c : Chan) (h : SignGroup n) (hc : h • c = c) :
    coefficient W J c = character J h * coefficient W J c := by
  rw [coefficient_equivariant (permRep n Chan) W hW]
  have e := congrArg (fun F => F (W 1) c) (rho_mul_projector (permRep n Chan) h J)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at e
  have h1 : permRep n Chan h (projector (permRep n Chan) J (W 1)) c =
      projector (permRep n Chan) J (W 1) c := by
    show (projector (permRep n Chan) J (W 1)) (h⁻¹ • c) = _
    rw [inv_smul_eq_iff.2 hc.symm]
  rw [h1] at e
  exact e

theorem charSupport_subset_stab (c₀ : Chan) (W : SignGroup n → (Chan → ℝ))
    (hW : ∀ g, W g = permRep n Chan g (W 1)) :
    ∀ J ∈ charSupport W, ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1 := by
  intro J hJ h hh
  have hne : coefficient W J ≠ 0 := hJ
  obtain ⟨c, hc⟩ : ∃ c, coefficient W J c ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (SignGroup n) c₀ c
  have hstab : h • g • c₀ = g • c₀ := by
    calc h • g • c₀ = (h * g) • c₀ := (mul_smul h g c₀).symm
      _ = (g * h) • c₀ := by rw [mul_comm]
      _ = g • h • c₀ := mul_smul g h c₀
      _ = g • c₀ := by rw [hh]
  have := coefficient_stab W hW J (g • c₀) h hstab
  exact mul_right_cancel₀ hc (this.symm.trans (one_mul _).symm)

theorem characters_linearIndependent :
    LinearIndependent ℝ (fun J : Finset (Fin n) => (fun g : SignGroup n => character J g)) := by
  have hN := signGroup_card_ne_zero (n := n)
  rw [Fintype.linearIndependent_iff]
  intro a ha K
  have hg : ∀ g, ∑ J, a J * character J g = 0 := fun g => by
    simpa [Finset.sum_apply] using congrFun ha g
  have h2 : ∑ g, character K g * ∑ J, a J * character J g =
      a K * (Fintype.card (SignGroup n) : ℝ) := by
    calc ∑ g, character K g * ∑ J, a J * character J g
        = ∑ J, a J * ∑ g, character K g * character J g := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun J _ => ?_)
          exact Finset.sum_congr rfl (fun g _ => by ring)
      _ = a K * (Fintype.card (SignGroup n) : ℝ) := by
          simp [sum_character_mul, mul_ite, Finset.sum_ite_eq]
  have h3 : a K * (Fintype.card (SignGroup n) : ℝ) = 0 := by
    rw [← h2]
    exact Finset.sum_eq_zero (fun g _ => by rw [hg g, mul_zero])
  exact (mul_eq_zero.1 h3).resolve_right hN

theorem card_stab_set_le [Finite Chan] (r : ℕ) (hr : Nat.card Chan = 2 ^ r) (c₀ : Chan) :
    Nat.card {J : Finset (Fin n) // ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1} ≤
      2 ^ r := by
  classical
  haveI : Fintype Chan := Fintype.ofFinite Chan
  haveI : Fintype {J : Finset (Fin n) // ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1} :=
    Fintype.ofFinite _
  have hex : ∀ J : {J : Finset (Fin n) // ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1},
      ∃ ψ : Chan → ℝ, ∀ g : SignGroup n, ψ (g • c₀) = character J.1 g := by
    intro J
    refine ⟨fun c => character J.1 (Classical.choose (MulAction.exists_smul_eq (SignGroup n) c₀ c)),
      fun g => ?_⟩
    show character J.1 (Classical.choose (MulAction.exists_smul_eq (SignGroup n) c₀ (g • c₀))) =
      character J.1 g
    have hspec := Classical.choose_spec (MulAction.exists_smul_eq (SignGroup n) c₀ (g • c₀))
    generalize Classical.choose (MulAction.exists_smul_eq (SignGroup n) c₀ (g • c₀)) = g' at hspec ⊢
    have hh : (g'⁻¹ * g) • c₀ = c₀ := by
      rw [mul_smul, ← hspec, inv_smul_smul]
    have h1 := J.2 (g'⁻¹ * g) hh
    rw [character_mul, signGroup_inv] at h1
    have h2 := character_sq J.1 g
    calc character J.1 g' = character J.1 g' * (character J.1 g * character J.1 g) := by
          rw [h2, mul_one]
      _ = (character J.1 g' * character J.1 g) * character J.1 g := by ring
      _ = character J.1 g := by rw [h1, one_mul]
  choose ψ hψ using hex
  have hcomp : (LinearMap.funLeft ℝ ℝ (fun g : SignGroup n => g • c₀)) ∘ ψ =
      fun J g => character J.1 g := by
    funext J g
    exact hψ J g
  have hLI : LinearIndependent ℝ ψ := by
    refine LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ (fun g : SignGroup n => g • c₀)) ?_
    rw [hcomp]
    exact characters_linearIndependent.comp Subtype.val Subtype.val_injective
  have hle := hLI.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hr] at hle
  exact hle

theorem finrank_span_stab_le [Finite Chan] (r : ℕ) (hr : Nat.card Chan = 2 ^ r) (c₀ : Chan)
    (S : Set (Finset (Fin n)))
    (hS : ∀ J ∈ S, ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (indexVector '' S)) ≤ r := by
  classical
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let A : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {v | ∃ J : Finset (Fin n),
        (∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1) ∧ indexVector J = v}
      add_mem' := by
        rintro _ _ ⟨I, hI, rfl⟩ ⟨K, hK, rfl⟩
        refine ⟨symmDiff I K, ?_, indexVector_symmDiff I K⟩
        intro h hh
        rw [character_symmDiff, hI h hh, hK h hh, one_mul]
      zero_mem' := ⟨∅, fun h _ => character_empty h, indexVector_empty⟩
      smul_mem' := by
        rintro c _ ⟨J, hJ, rfl⟩
        rcases h2 c with rfl | rfl
        · exact ⟨∅, fun h _ => character_empty h, by rw [zero_smul, indexVector_empty]⟩
        · exact ⟨J, hJ, by rw [one_smul]⟩ }
  have hspan : Submodule.span (ZMod 2) (indexVector '' S) ≤ A := by
    rw [Submodule.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    exact ⟨J, hS J hJ, rfl⟩
  have h1 := Submodule.finrank_mono hspan
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype {J : Finset (Fin n) // ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1} :=
    Fintype.ofFinite _
  have hinj : Function.Injective (fun v : A =>
      (⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩ :
        {J : Finset (Fin n) // ∀ h : SignGroup n, h • c₀ = c₀ → character J h = 1})) := by
    intro v w hvw
    apply Subtype.ext
    rw [← (Classical.choose_spec v.2).2, ← (Classical.choose_spec w.2).2]
    exact congrArg (fun x => indexVector x.1) hvw
  have hcardA := Fintype.card_le_of_injective _ hinj
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcardA
  have hcardI := card_stab_set_le (n := n) (Chan := Chan) r hr c₀
  have hpow : Nat.card A = 2 ^ Module.finrank (ZMod 2) A := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := A), ZMod.card]
  by_contra hlt
  push_neg at hlt
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (lt_of_lt_of_le hlt h1)
  omega

/-- Items 4(ii) of Theorem 366: a sum of at most `r` independent vectors of the support. -/
theorem exists_independent_sum (S : Set (Finset (Fin n))) (r : ℕ)
    (hfin : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (indexVector '' S)) ≤ r)
    (I : Finset (Fin n))
    (hI : indexVector I ∈ Submodule.span (ZMod 2) (indexVector '' S)) :
    ∃ s : Finset (Finset (Fin n)), (↑s : Set (Finset (Fin n))) ⊆ S ∧ s.card ≤ r ∧
      LinearIndependent (ZMod 2) (fun x : s => indexVector x.1) ∧
      indexVector I = ∑ x ∈ s, indexVector x := by
  classical
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨t, hts, htcard, htspan, htind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn (ZMod 2) (indexVector '' S)
  obtain ⟨s₀, hs₀, hs₀S⟩ : ∃ s₀ : Finset (Finset (Fin n)),
      s₀.image indexVector = t ∧ ∀ x ∈ s₀, x ∈ S := by
    refine ⟨Finset.univ.filter (fun x => indexVector x ∈ t), ?_, ?_⟩
    · ext v
      constructor
      · intro hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
        exact (Finset.mem_filter.1 hx).2
      · intro hv
        obtain ⟨y, hy, rfl⟩ := hts (Finset.mem_coe.2 hv)
        exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hts (Finset.mem_coe.2 (Finset.mem_filter.1 hx).2)
      rw [← indexVector_injective hyx]
      exact hy
  have hI' : indexVector I ∈ Submodule.span (ZMod 2) (t : Set (Fin n → ZMod 2)) := by
    rw [htspan]
    exact hI
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hI'
  refine ⟨s₀.filter (fun x => c (indexVector x) = 1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hs₀S x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
  · calc (s₀.filter (fun x => c (indexVector x) = 1)).card ≤ s₀.card := Finset.card_filter_le _ _
      _ = t.card := by
        rw [← hs₀, Finset.card_image_of_injective _ indexVector_injective]
      _ ≤ r := htcard ▸ hfin
  · have hmem : ∀ x : s₀.filter (fun x => c (indexVector x) = 1),
        indexVector x.1 ∈ (t : Set (Fin n → ZMod 2)) := by
      intro x
      rw [← hs₀]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 x.2).1)
    let f : s₀.filter (fun x => c (indexVector x) = 1) → (t : Set (Fin n → ZMod 2)) :=
      fun x => ⟨indexVector x.1, hmem x⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      exact Subtype.ext (indexVector_injective (congrArg Subtype.val hxy))
    have key : LinearIndependent (ZMod 2) (fun y : (t : Set (Fin n → ZMod 2)) => (y : Fin n → ZMod 2)) :=
      htind
    exact key.comp f hinj
  · rw [← hc, ← hs₀, Finset.sum_image (indexVector_injective.injOn), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rcases h2 (c (indexVector x)) with h | h <;> simp [h]

/-- Item 4 of Theorem 366. -/
theorem orbit_nonlinearity (r : ℕ) (hr : Nat.card Chan = 2 ^ r) (W : SignGroup n → (Chan → ℝ))
    (hW : ∀ g, W g = permRep n Chan g (W 1)) (φ : ℝ → ℝ) :
    (∀ I ∈ charSupport (fun g c => φ (W g c)),
        indexVector I ∈ Submodule.span (ZMod 2) (indexVector '' charSupport W)) ∧
      (∀ I ∈ charSupport (fun g c => φ (W g c)),
        ∃ s : Finset (Finset (Fin n)), (↑s : Set (Finset (Fin n))) ⊆ charSupport W ∧
          s.card ≤ r ∧ LinearIndependent (ZMod 2) (fun x : s => indexVector x.1) ∧
          indexVector I = ∑ x ∈ s, indexVector x) ∧
      ∀ m, tableOrder W ≤ m → tableOrder (fun g c => φ (W g c)) ≤ r * m := by
  have hpos : 0 < Nat.card Chan := by
    rw [hr]
    positivity
  obtain ⟨⟨c₀⟩, hfinite⟩ := Nat.card_pos_iff.1 hpos
  have hi : ∀ I ∈ charSupport (fun g c => φ (W g c)),
      indexVector I ∈ Submodule.span (ZMod 2) (indexVector '' charSupport W) := by
    refine charSupport_subset_span _ _ (fun t ht g => ?_)
    show (fun c => φ (W (g * t) c)) = fun c => φ (W g c)
    rw [table_stab W t ht g]
  have hfin := finrank_span_stab_le r hr c₀ (charSupport W) (charSupport_subset_stab c₀ W hW)
  have hii : ∀ I ∈ charSupport (fun g c => φ (W g c)),
      ∃ s : Finset (Finset (Fin n)), (↑s : Set (Finset (Fin n))) ⊆ charSupport W ∧
        s.card ≤ r ∧ LinearIndependent (ZMod 2) (fun x : s => indexVector x.1) ∧
        indexVector I = ∑ x ∈ s, indexVector x :=
    fun I hI => exists_independent_sum _ r hfin I (hi I hI)
  refine ⟨hi, hii, fun m hm => ?_⟩
  rw [tableOrder_le_iff]
  intro I hI
  obtain ⟨s, hsW, hscard, -, hsum⟩ := hii I hI
  have hsub : I ⊆ s.biUnion id := by
    intro i hiI
    have h1 : indexVector I i ≠ 0 := by
      simp [indexVector, hiI]
    rw [hsum, Finset.sum_apply] at h1
    obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
    by_contra hxi
    have hxi' : i ∉ x := hxi
    exact hx0 (by simp [indexVector, hxi'])
  calc I.card ≤ (s.biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ s, (id x).card := Finset.card_biUnion_le
    _ ≤ s.card * m := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ (fun x hx => ?_)
      exact (card_le_tableOrder W (hsW hx)).trans hm
    _ ≤ r * m := Nat.mul_le_mul_right m hscard

end Orbit

end
end LTIntRelease.LTInt.Ch4
