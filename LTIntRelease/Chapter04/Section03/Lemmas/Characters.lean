/- Helper lemmas of Section 4.3: character laws of an equivariant diagram (Theorem 366),
the part that does not need the structure of a nonlinear map. -/
import LTIntRelease.Chapter04.Section03.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section

section Basics
variable {n : ℕ}

theorem signGroup_inv (g : SignGroup n) : g⁻¹ = g :=
  funext fun i => (Pi.inv_apply g i).trans (Int.units_inv_eq_self (g i))

theorem signGroup_card : (Fintype.card (SignGroup n) : ℝ) = 2 ^ n := by
  have : Fintype.card (SignGroup n) = 2 ^ n := by
    simp [SignGroup]
  rw [this]
  push_cast
  rfl

theorem signGroup_card_ne_zero : (Fintype.card (SignGroup n) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem character_sq (I : Finset (Fin n)) (g : SignGroup n) :
    character I g * character I g = 1 := by
  rw [← character_mul]
  have : g * g = 1 := by
    calc g * g = g * g⁻¹ := by rw [signGroup_inv]
      _ = 1 := mul_inv_cancel g
  rw [this, character_one]

theorem character_empty (g : SignGroup n) : character ∅ g = 1 := by
  simp [character]

theorem character_eq_prod_univ (I : Finset (Fin n)) (g : SignGroup n) :
    character I g = ∏ i, if i ∈ I then (((g i : ℤˣ) : ℤ) : ℝ) else 1 := by
  unfold character
  rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem character_symmDiff (I K : Finset (Fin n)) (g : SignGroup n) :
    character (symmDiff I K) g = character I g * character K g := by
  rw [character_eq_prod_univ, character_eq_prod_univ, character_eq_prod_univ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hsq : (((g i : ℤˣ) : ℤ) : ℝ) * (((g i : ℤˣ) : ℤ) : ℝ) = 1 := by
    have h : ((g i : ℤˣ) : ℤ) * ((g i : ℤˣ) : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]
      rfl
    exact_mod_cast h
  by_cases hI : i ∈ I <;> by_cases hK : i ∈ K <;> simp [Finset.mem_symmDiff, hI, hK, hsq]

theorem sum_character (J : Finset (Fin n)) :
    ∑ g : SignGroup n, character J g =
      if J = ∅ then (Fintype.card (SignGroup n) : ℝ) else 0 := by
  by_cases hJ : J = ∅
  · subst hJ
    simp [character]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hJ
    let t : SignGroup n := Function.update 1 i (-1)
    have ht : character J t = -1 := by
      unfold character
      rw [Finset.prod_eq_single_of_mem i hi]
      · simp [t]
      · intro j _ hji
        simp [t, hji]
    have h1 : ∑ g : SignGroup n, character J (g * t) = ∑ g : SignGroup n, character J g :=
      Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun x => rfl)
    have h2 : ∑ g : SignGroup n, character J (g * t) = -∑ g : SignGroup n, character J g := by
      simp [character_mul, ht, Finset.sum_neg_distrib]
    rw [if_neg hJ]
    linarith

theorem sum_character_mul (I K : Finset (Fin n)) :
    ∑ g : SignGroup n, character I g * character K g =
      if I = K then (Fintype.card (SignGroup n) : ℝ) else 0 := by
  rw [Finset.sum_congr rfl (fun g _ => (character_symmDiff I K g).symm), sum_character]
  have e : symmDiff I K = ∅ ↔ I = K := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  exact if_congr e rfl rfl

theorem sum_character_index (g : SignGroup n) :
    ∑ I : Finset (Fin n), character I g =
      if g = 1 then (Fintype.card (SignGroup n) : ℝ) else 0 := by
  have h1 : ∑ I : Finset (Fin n), character I g = ∏ i, (1 + (((g i : ℤˣ) : ℤ) : ℝ)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    rfl
  rw [h1]
  by_cases hg : g = 1
  · subst hg
    rw [if_pos rfl, signGroup_card]
    simp
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, g i ≠ 1 := by
      by_contra h
      push_neg at h
      exact hg (funext h)
    have : g i = -1 := (Int.units_eq_one_or (g i)).resolve_left hi
    rw [if_neg hg]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [this])

end Basics

section Projectors
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  (ρ : Representation ℝ (SignGroup n) V)

theorem rho_mul_projector (g : SignGroup n) (I : Finset (Fin n)) :
    ρ g * projector ρ I = character I g • projector ρ I := by
  have key : ∑ h, character I h • ρ (g * h) = ∑ k, (character I g * character I k) • ρ k := by
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
    simp only [Equiv.coe_mulLeft, character_mul]
    congr 1
    rw [← mul_assoc, character_sq, one_mul]
  unfold projector
  rw [mul_smul_comm]
  have e : ρ g * ∑ h, character I h • ρ h = ∑ h, character I h • ρ (g * h) := by
    simp only [Finset.mul_sum, mul_smul_comm, ← map_mul]
  rw [e, key]
  simp only [mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

theorem projector_commute (g : SignGroup n) (I : Finset (Fin n)) :
    Commute (ρ g) (projector ρ I) := by
  show ρ g * projector ρ I = projector ρ I * ρ g
  unfold projector
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, mul_comm g h]

theorem projector_mul (I K : Finset (Fin n)) :
    projector ρ I * projector ρ K = if I = K then projector ρ I else 0 := by
  have hN := signGroup_card_ne_zero (n := n)
  have hI : projector ρ I = (1 / (Fintype.card (SignGroup n) : ℝ)) • ∑ g, character I g • ρ g :=
    rfl
  calc projector ρ I * projector ρ K
      = (1 / (Fintype.card (SignGroup n) : ℝ)) • ∑ g, character I g • (ρ g * projector ρ K) := by
        rw [hI, smul_mul_assoc, Finset.sum_mul]
        simp only [smul_mul_assoc]
    _ = (1 / (Fintype.card (SignGroup n) : ℝ)) •
          ∑ g, (character I g * character K g) • projector ρ K := by
        congr 1
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [rho_mul_projector, smul_smul]
    _ = ((1 / (Fintype.card (SignGroup n) : ℝ)) * ∑ g, character I g * character K g) •
          projector ρ K := by
        rw [← Finset.sum_smul, smul_smul]
    _ = if I = K then projector ρ I else 0 := by
        rw [sum_character_mul]
        split_ifs with h
        · subst h
          rw [one_div_mul_cancel hN, one_smul]
        · rw [mul_zero, zero_smul]

theorem projector_sum : ∑ I : Finset (Fin n), projector ρ I = 1 := by
  have hN := signGroup_card_ne_zero (n := n)
  have e : ∑ I : Finset (Fin n), projector ρ I =
      (1 / (Fintype.card (SignGroup n) : ℝ)) • ∑ g, (∑ I : Finset (Fin n), character I g) • ρ g := by
    unfold projector
    rw [← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun g _ => Finset.sum_smul.symm)
  rw [e]
  simp only [sum_character_index, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, map_one]
  rw [smul_smul]
  have : (1 / (Fintype.card (SignGroup n) : ℝ)) * (Fintype.card (SignGroup n) : ℝ) = 1 :=
    one_div_mul_cancel hN
  rw [this, one_smul]

theorem projector_trivial_empty : projector (1 : Representation ℝ (SignGroup n) V) ∅ = 1 := by
  have hN := signGroup_card_ne_zero (n := n)
  unfold projector
  simp only [character_empty, MonoidHom.one_apply, one_smul, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hN, one_smul]

end Projectors

section Coefficients
variable {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

theorem coefficient_eq_zero {W : SignGroup n → V} {I : Finset (Fin n)} (h : I ∉ charSupport W) :
    coefficient W I = 0 :=
  not_not.1 h

theorem coefficient_map (L : V →ₗ[ℝ] V') (W : SignGroup n → V) (I : Finset (Fin n)) :
    coefficient (fun g => L (W g)) I = L (coefficient W I) := by
  simp [coefficient, map_smul, map_sum]

theorem coefficient_add (W W₂ : SignGroup n → V) (I : Finset (Fin n)) :
    coefficient (fun g => W g + W₂ g) I = coefficient W I + coefficient W₂ I := by
  simp [coefficient, smul_add, Finset.sum_add_distrib]

theorem coefficient_smul (c : ℝ) (W : SignGroup n → V) (I : Finset (Fin n)) :
    coefficient (fun g => c • W g) I = c • coefficient W I := by
  simp only [coefficient, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun g _ => by module)

theorem coefficient_sum {ι : Type*} (M : Finset ι) (v : ι → SignGroup n → V)
    (I : Finset (Fin n)) :
    coefficient (fun g => ∑ j ∈ M, v j g) I = ∑ j ∈ M, coefficient (v j) I := by
  simp only [coefficient, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem coefficient_const (b : V) (I : Finset (Fin n)) :
    coefficient (fun _ => b) I = if I = ∅ then b else 0 := by
  have hN := signGroup_card_ne_zero (n := n)
  unfold coefficient
  rw [← Finset.sum_smul, sum_character]
  split_ifs with h
  · rw [smul_smul, one_div_mul_cancel hN, one_smul]
  · simp

theorem coefficient_character (K : Finset (Fin n)) (x : V) (J : Finset (Fin n)) :
    coefficient (fun g => character K g • x) J = if J = K then x else 0 := by
  have hN := signGroup_card_ne_zero (n := n)
  unfold coefficient
  simp only [smul_smul]
  rw [← Finset.sum_smul, sum_character_mul]
  split_ifs with h
  · rw [smul_smul, one_div_mul_cancel hN, one_smul]
  · simp

theorem fourier_inversion (W : SignGroup n → V) (g : SignGroup n) :
    ∑ I : Finset (Fin n), character I g • coefficient W I = W g := by
  have hN := signGroup_card_ne_zero (n := n)
  calc ∑ I : Finset (Fin n), character I g • coefficient W I
      = ∑ I : Finset (Fin n), (1 / (Fintype.card (SignGroup n) : ℝ)) •
          ∑ h, (character I g * character I h) • W h := by
        refine Finset.sum_congr rfl (fun I _ => ?_)
        simp only [coefficient]
        rw [smul_comm, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun h _ => (mul_smul _ _ _).symm)
    _ = (1 / (Fintype.card (SignGroup n) : ℝ)) •
          ∑ h, (∑ I : Finset (Fin n), character I g * character I h) • W h := by
        rw [← Finset.smul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun h _ => Finset.sum_smul.symm)
    _ = (1 / (Fintype.card (SignGroup n) : ℝ)) •
          ∑ h, (if h = g then (Fintype.card (SignGroup n) : ℝ) else 0) • W h := by
        congr 1
        refine Finset.sum_congr rfl (fun h _ => ?_)
        have e : ∑ I : Finset (Fin n), character I g * character I h =
            ∑ I : Finset (Fin n), character I (g * h) :=
          Finset.sum_congr rfl (fun I _ => (character_mul I g h).symm)
        rw [e, sum_character_index]
        have e2 : g * h = 1 ↔ h = g := by
          rw [mul_eq_one_iff_eq_inv, signGroup_inv]
          exact eq_comm
        exact congrArg (· • W h) (if_congr e2 rfl rfl)
    _ = W g := by
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [smul_smul, one_div_mul_cancel hN, one_smul]

variable (ρ : Representation ℝ (SignGroup n) V)

theorem coefficient_equivariant (W : SignGroup n → V) (hW : ∀ g, W g = ρ g (W 1))
    (I : Finset (Fin n)) : coefficient W I = projector ρ I (W 1) := by
  unfold coefficient projector
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [hW g]

theorem projector_change (ρ' : Representation ℝ (SignGroup n) V') (C : V ≃ₗ[ℝ] V')
    (hC : ∀ g v, C (ρ g v) = ρ' g (C v)) (I : Finset (Fin n)) :
    projector ρ' I = C.toLinearMap ∘ₗ projector ρ I ∘ₗ C.symm.toLinearMap := by
  ext w
  simp [projector, map_sum, map_smul, hC]

theorem projector_intertwine (ρ' : Representation ℝ (SignGroup n) V') (L : V →ₗ[ℝ] V')
    (hL : ∀ g v, L (ρ g v) = ρ' g (L v)) (I : Finset (Fin n)) :
    L ∘ₗ projector ρ I = projector ρ' I ∘ₗ L := by
  ext v
  simp [projector, map_sum, map_smul, hL]

end Coefficients

section Items
variable {n : ℕ} {V V' V'' J U U' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
  [Module ℝ V'] [AddCommGroup V''] [Module ℝ V''] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup U'] [Module ℝ U']

theorem charSupport_map (L : V →ₗ[ℝ] V') (W : SignGroup n → V) :
    charSupport (fun g => L (W g)) ⊆ charSupport W := by
  intro I hI
  by_contra h
  apply hI
  show coefficient _ I = 0
  rw [coefficient_map, coefficient_eq_zero h, map_zero]

theorem charSupport_add (W W₂ : SignGroup n → V) :
    charSupport (fun g => W g + W₂ g) ⊆ charSupport W ∪ charSupport W₂ := by
  intro I hI
  by_contra h
  apply hI
  rw [Set.mem_union, not_or] at h
  show coefficient _ I = 0
  rw [coefficient_add, coefficient_eq_zero h.1, coefficient_eq_zero h.2, add_zero]

theorem charSupport_prod (W : SignGroup n → V) (W₂ : SignGroup n → V') :
    charSupport (fun g => (W g, W₂ g)) ⊆ charSupport W ∪ charSupport W₂ := by
  intro I hI
  by_contra h
  apply hI
  rw [Set.mem_union, not_or] at h
  show coefficient _ I = 0
  refine Prod.ext ?_ ?_
  · exact (coefficient_map (LinearMap.fst ℝ V V') (fun g => (W g, W₂ g)) I).symm.trans
      (coefficient_eq_zero h.1)
  · exact (coefficient_map (LinearMap.snd ℝ V V') (fun g => (W g, W₂ g)) I).symm.trans
      (coefficient_eq_zero h.2)

theorem charSupport_affine (L : V →ₗ[ℝ] V') (b : V') (W : SignGroup n → V) :
    charSupport (fun g => L (W g) + b) ⊆ charSupport W ∪ {∅} := by
  intro I hI
  by_contra h
  apply hI
  rw [Set.mem_union, not_or] at h
  show coefficient _ I = 0
  have hne : I ≠ ∅ := fun e => h.2 (by simp [e])
  rw [coefficient_add (fun g => L (W g)) (fun _ => b), coefficient_map,
    coefficient_eq_zero h.1, coefficient_const, if_neg hne, map_zero, add_zero]

theorem intertwiner_affine (ρ : Representation ℝ (SignGroup n) V)
    (ρ' : Representation ℝ (SignGroup n) V') (L : V →ₗ[ℝ] V') (hL : ∀ g v, L (ρ g v) = ρ' g (L v))
    (b : V') : (∀ (x : V) g, ρ' g (L x + b) = L (ρ g x) + b) ↔ ∀ g, ρ' g b = b := by
  constructor
  · intro h g
    have := h 0 g
    simpa using this
  · intro h x g
    rw [map_add, ← hL, h g]

theorem attention_invariant {J : Type*} (β : U →ₗ[ℝ] U' →ₗ[ℝ] ℝ)
    (ρQ : Representation ℝ (SignGroup n) U) (ρK : Representation ℝ (SignGroup n) U')
    (hβ : ∀ g x y, β (ρQ g x) (ρK g y) = β x y) (ψ : J → ℝ → ℝ) (M : Finset J) (q : U)
    (k : J → U') (j : J) (g : SignGroup n) :
    attentionWeight β ρQ ρK ψ M q k j g = attentionWeight β ρQ ρK ψ M q k j 1 := by
  simp only [attentionWeight, hβ]

theorem charSupport_aggregate {J : Type*} (β : U →ₗ[ℝ] U' →ₗ[ℝ] ℝ)
    (ρQ : Representation ℝ (SignGroup n) U) (ρK : Representation ℝ (SignGroup n) U')
    (hβ : ∀ g x y, β (ρQ g x) (ρK g y) = β x y) (ψ : J → ℝ → ℝ) (M : Finset J) (q : U)
    (k : J → U') (v : J → SignGroup n → V) :
    charSupport (fun g => ∑ j ∈ M, attentionWeight β ρQ ρK ψ M q k j g • v j g) ⊆
      ⋃ j ∈ M, charSupport (v j) := by
  intro I hI
  by_contra h
  apply hI
  show coefficient _ I = 0
  have e : (fun g => ∑ j ∈ M, attentionWeight β ρQ ρK ψ M q k j g • v j g) =
      fun g => ∑ j ∈ M, attentionWeight β ρQ ρK ψ M q k j 1 • v j g :=
    funext fun g => Finset.sum_congr rfl (fun j _ => by rw [attention_invariant β ρQ ρK hβ])
  rw [e, coefficient_sum M (fun j g => attentionWeight β ρQ ρK ψ M q k j 1 • v j g)]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [coefficient_smul]
  have : coefficient (v j) I = 0 :=
    coefficient_eq_zero (fun hmem => h (Set.mem_iUnion₂.2 ⟨j, hj, hmem⟩))
  rw [this, smul_zero]

theorem charSupport_normalized (ρ : Representation ℝ (SignGroup n) V) (s : V → ℝ) (a : ℝ → ℝ)
    (L : V →ₗ[ℝ] V') (hs : ∀ g v, s (ρ g v) = s v) (W : SignGroup n → V)
    (hW : ∀ g, W g = ρ g (W 1)) :
    charSupport (fun g => a (s (W g)) • L (W g)) ⊆ charSupport W ∧
      ∀ ρ' : Representation ℝ (SignGroup n) V', (∀ g v, L (ρ g v) = ρ' g (L v)) →
        ∀ g, a (s (W g)) • L (W g) = ρ' g (a (s (W 1)) • L (W 1)) := by
  have hc : ∀ g, a (s (W g)) = a (s (W 1)) := fun g => by rw [hW g, hs]
  refine ⟨?_, ?_⟩
  · intro I hI
    by_contra h
    apply hI
    show coefficient _ I = 0
    have e : (fun g => a (s (W g)) • L (W g)) = fun g => a (s (W 1)) • L (W g) :=
      funext fun g => by rw [hc g]
    rw [e, coefficient_smul (a (s (W 1))) (fun g => L (W g)), coefficient_map,
      coefficient_eq_zero h, map_zero, smul_zero]
  · intro ρ' hL g
    rw [hc g, hW g, hL, map_smul]

theorem projector_removal_commute (ρ : Representation ℝ (SignGroup n) V)
    (S : Finset (Finset (Fin n))) (g : SignGroup n) :
    ρ g * (1 - ∑ I ∈ S, projector ρ I) = (1 - ∑ I ∈ S, projector ρ I) * ρ g :=
  ((Commute.one_right (ρ g)).sub_right
    (Commute.sum_right S _ (ρ g) (fun I _ => projector_commute ρ g I))).eq

theorem removal_equivariant (ρ : Representation ℝ (SignGroup n) V)
    (S : Finset (Finset (Fin n))) (W : SignGroup n → V) (hW : ∀ g, W g = ρ g (W 1))
    (ρ' : Representation ℝ (SignGroup n) V') (T : V → V')
    (hT : ∀ g v, v ∈ LinearMap.range (1 - ∑ I ∈ S, projector ρ I) → T (ρ g v) = ρ' g (T v))
    (g : SignGroup n) :
    T ((1 - ∑ I ∈ S, projector ρ I) (W g)) =
      ρ' g (T ((1 - ∑ I ∈ S, projector ρ I) (W 1))) := by
  have e : (1 - ∑ I ∈ S, projector ρ I) (W g) =
      ρ g ((1 - ∑ I ∈ S, projector ρ I) (W 1)) := by
    rw [hW g]
    exact (congrArg (fun F => F (W 1)) (projector_removal_commute ρ S g)).symm
  rw [e]
  exact hT g _ ⟨W 1, rfl⟩

theorem attention_removal_counterexample :
    ∃ (ρQ ρK : Representation ℝ (SignGroup 1) ℝ) (β : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
      (_ : ∀ g x y, β (ρQ g x) (ρK g y) = β x y) (S₁ S₂ : Finset (Finset (Fin 1)))
      (ψ : Fin 2 → ℝ → ℝ) (M : Finset (Fin 2)) (q : ℝ) (k : Fin 2 → ℝ) (j : Fin 2),
      attentionWeight β ρQ ρK ψ M ((1 - ∑ I ∈ S₁, projector ρQ I) q)
          (fun i => (1 - ∑ I ∈ S₂, projector ρK I) (k i)) j 1 ≠
        attentionWeight β ρQ ρK ψ M q k j 1 := by
  refine ⟨1, 1, LinearMap.mul ℝ ℝ, fun g x y => by simp, {∅}, ∅, fun _ x => x, Finset.univ, 1,
    fun i => if i = 0 then 1 else 3, 0, ?_⟩
  simp only [Finset.sum_singleton, projector_trivial_empty, Finset.sum_empty, sub_zero, sub_self,
    attentionWeight, LinearMap.zero_apply, MonoidHom.one_apply, Module.End.one_apply,
    Fin.sum_univ_two]
  norm_num

end Items

section Products
variable {n : ℕ} {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
  [Module ℝ V'] [AddCommGroup V''] [Module ℝ V'']

theorem tableOrder_le_iff (W : SignGroup n → V) (m : ℕ) :
    tableOrder W ≤ m ↔ ∀ I ∈ charSupport W, I.card ≤ m := by
  classical
  unfold tableOrder
  rw [Finset.sup_le_iff]
  exact ⟨fun h I hI => h I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩),
    fun h I hI => h I (Finset.mem_filter.1 hI).2⟩

theorem card_le_tableOrder (W : SignGroup n → V) {I : Finset (Fin n)} (hI : I ∈ charSupport W) :
    I.card ≤ tableOrder W :=
  (tableOrder_le_iff W _).1 le_rfl I hI

/-- Item 5 of Theorem 366: the coefficients of a bilinear product. -/
theorem coefficient_bilinear (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (W₁ : SignGroup n → V)
    (W₂ : SignGroup n → V') (J₀ : Finset (Fin n)) :
    coefficient (fun g => B (W₁ g) (W₂ g)) J₀ =
      ∑ p ∈ Finset.univ.filter
          (fun p : Finset (Fin n) × Finset (Fin n) => symmDiff p.1 p.2 = J₀),
        B (coefficient W₁ p.1) (coefficient W₂ p.2) := by
  have e : ∀ g, B (W₁ g) (W₂ g) = ∑ p : Finset (Fin n) × Finset (Fin n),
      character (symmDiff p.1 p.2) g • B (coefficient W₁ p.1) (coefficient W₂ p.2) := by
    intro g
    conv_lhs => rw [← fourier_inversion W₁ g, ← fourier_inversion W₂ g]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    show _ = character (symmDiff I K) g • _
    rw [character_symmDiff, smul_smul, mul_comm]
  have e' : (fun g => B (W₁ g) (W₂ g)) = fun g => ∑ p : Finset (Fin n) × Finset (Fin n),
      character (symmDiff p.1 p.2) g • B (coefficient W₁ p.1) (coefficient W₂ p.2) :=
    funext e
  rw [e', coefficient_sum (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n)))
    (fun (p : Finset (Fin n) × Finset (Fin n)) g => character (symmDiff p.1 p.2) g •
      B (coefficient W₁ p.1) (coefficient W₂ p.2)) J₀, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [coefficient_character]
  by_cases h : symmDiff p.1 p.2 = J₀
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

theorem tableOrder_bilinear (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (W₁ : SignGroup n → V)
    (W₂ : SignGroup n → V') :
    tableOrder (fun g => B (W₁ g) (W₂ g)) ≤ tableOrder W₁ + tableOrder W₂ := by
  rw [tableOrder_le_iff]
  intro J₀ hJ₀
  have h : coefficient (fun g => B (W₁ g) (W₂ g)) J₀ ≠ 0 := hJ₀
  rw [coefficient_bilinear] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp' : symmDiff p.1 p.2 = J₀ := (Finset.mem_filter.1 hp).2
  have h1 : coefficient W₁ p.1 ≠ 0 := fun e => hne (by rw [e, map_zero, LinearMap.zero_apply])
  have h2 : coefficient W₂ p.2 ≠ 0 := fun e => hne (by rw [e, map_zero])
  have hsub : J₀ ⊆ p.1 ∪ p.2 := by
    intro x hx
    rw [← hp', Finset.mem_symmDiff] at hx
    rw [Finset.mem_union]
    rcases hx with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (card_le_tableOrder W₁ h1) (card_le_tableOrder W₂ h2)))

theorem coefficient_character_self (K I : Finset (Fin n)) :
    coefficient (fun g => character K g) I = if I = K then 1 else 0 := by
  have := coefficient_character K (1 : ℝ) I
  simpa using this

/-- Item 5 of Theorem 366: the product of two tables of order at most one can have order two. -/
theorem product_order_example :
    ∃ (ρ₁ ρ₂ : Representation ℝ (SignGroup 2) ℝ) (W₁ W₂ : SignGroup 2 → ℝ),
      (∀ g, W₁ g = ρ₁ g (W₁ 1)) ∧ (∀ g, W₂ g = ρ₂ g (W₂ 1)) ∧
      tableOrder W₁ ≤ 1 ∧ tableOrder W₂ ≤ 1 ∧ 1 < tableOrder (fun g => W₁ g * W₂ g) := by
  refine ⟨charRep 2 {0}, charRep 2 {1}, fun g => character {0} g, fun g => character {1} g,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    simp [charRep, character_one]
  · intro g
    simp [charRep, character_one]
  · rw [tableOrder_le_iff]
    intro I hI
    have h : coefficient (fun g => character {0} g) I ≠ 0 := hI
    rw [coefficient_character_self] at h
    by_cases hIK : I = {0}
    · rw [hIK]
      simp
    · exact absurd (if_neg hIK) h
  · rw [tableOrder_le_iff]
    intro I hI
    have h : coefficient (fun g => character {1} g) I ≠ 0 := hI
    rw [coefficient_character_self] at h
    by_cases hIK : I = {1}
    · rw [hIK]
      simp
    · exact absurd (if_neg hIK) h
  · have e : (fun g : SignGroup 2 => character ({0} : Finset (Fin 2)) g *
        character ({1} : Finset (Fin 2)) g) =
        fun g => character (symmDiff ({0} : Finset (Fin 2)) {1}) g :=
      funext fun g => (character_symmDiff _ _ g).symm
    rw [e]
    have hmem : symmDiff ({0} : Finset (Fin 2)) {1} ∈
        charSupport (fun g : SignGroup 2 => character (symmDiff ({0} : Finset (Fin 2)) {1}) g) := by
      show coefficient _ _ ≠ 0
      rw [coefficient_character_self, if_pos rfl]
      exact one_ne_zero
    have := card_le_tableOrder _ hmem
    have hc : (symmDiff ({0} : Finset (Fin 2)) {1}).card = 2 := by decide
    omega

end Products

end
end LTIntRelease.LTInt.Ch4
