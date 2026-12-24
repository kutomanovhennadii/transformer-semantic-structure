/- Lemmas for Corollary 297 (Section 3.6, Chapter 3): the model B of the collision, the dimensions of
its remainders and the limit of their ratio. -/
import Mathlib
import LTIntRelease.Chapter03.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTabs
noncomputable section
universe u v w

section ModelB
variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Y : Type w}

/-- The model B on the texts over three states `x`: the table of the states is the text itself. -/
def modelBRep (x : Fin 3 → E) (n : ℕ) : Representation (Fin n → Fin 3) (fun _ : Fin n => E) where
  state j ω := x (ω j)

/-- The positional readings `g` of the prefix of length `i`. -/
def modelBObs (g : Fin 3 → Y) (n i : ℕ) :
    (Fin n → Fin 3) → ({j : Fin n // j.val < i} → Y) := fun ω j => g (ω j.1)

theorem card_index (n i : ℕ) (hi : i ≤ n) : Fintype.card {j : Fin n // j.val < i} = i := by
  have e : {j : Fin n // j.val < i} ≃ Fin i :=
    { toFun := fun j => ⟨j.1.val, j.2⟩
      invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.2 hi⟩, k.2⟩
      left_inv := fun j => rfl
      right_inv := fun k => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem restrict_surj (n i : ℕ) :
    Function.Surjective
      (fun (ω : Fin n → Fin 3) (j : {j : Fin n // j.val < i}) => ω j.1) := by
  intro s
  classical
  exact ⟨fun j => if h : j.val < i then s ⟨j, h⟩ else 0, by funext j; simp [j.2]⟩

theorem card_reached (x : Fin 3 → E) (hx : Function.Injective x) (n i : ℕ) (hi : i ≤ n) :
    Nat.card ((modelBRep x n).reached i) = 3 ^ i := by
  have hG : Function.Injective
      (fun (s : {j : Fin n // j.val < i} → Fin 3) (j : {j : Fin n // j.val < i}) => x (s j)) :=
    fun s s' h => funext fun j => hx (congrFun h j)
  have hr : (modelBRep x n).reached i = Set.range
      (fun (s : {j : Fin n // j.val < i} → Fin 3) (j : {j : Fin n // j.val < i}) => x (s j)) := by
    unfold Representation.reached
    have : (modelBRep x n).prefixMap i =
        (fun (s : {j : Fin n // j.val < i} → Fin 3) (j : {j : Fin n // j.val < i}) => x (s j)) ∘
          (fun (ω : Fin n → Fin 3) (j : {j : Fin n // j.val < i}) => ω j.1) := rfl
    rw [this, (restrict_surj n i).range_comp]
  rw [hr, Nat.card_range_of_injective hG, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, card_index n i hi]

theorem card_range_obs (g : Fin 3 → Y) (hg01 : g 0 = g 1) (hg02 : g 0 ≠ g 2) (n i : ℕ)
    (hi : i ≤ n) : Nat.card (Set.range (modelBObs g n i)) = 2 ^ i := by
  let h₂ : Bool → Y := fun b => if b then g 2 else g 0
  have hg20 : g 2 ≠ g 0 := hg02.symm
  have h₂inj : Function.Injective h₂ := by
    intro a b h
    cases a <;> cases b <;> simp_all [h₂]
  let H : ({j : Fin n // j.val < i} → Bool) → ({j : Fin n // j.val < i} → Y) :=
    fun t j => h₂ (t j)
  have hH : Function.Injective H := fun t t' h => funext fun j => h₂inj (congrFun h j)
  let Q : ({j : Fin n // j.val < i} → Fin 3) → ({j : Fin n // j.val < i} → Bool) :=
    fun s j => decide (s j = 2)
  have hQ : Function.Surjective Q := by
    intro t
    refine ⟨fun j => if t j then 2 else 0, ?_⟩
    funext j
    cases h : t j <;> simp [Q, h]
  have hk : ∀ k, g k = h₂ (decide (k = 2)) := by
    intro k
    fin_cases k <;> simp [h₂, hg01]
  have hobs : modelBObs g n i = H ∘ (Q ∘ (fun (ω : Fin n → Fin 3)
      (j : {j : Fin n // j.val < i}) => ω j.1)) := by
    funext ω j
    exact hk (ω j.1)
  rw [hobs, ((hQ.comp (restrict_surj n i))).range_comp, Nat.card_range_of_injective hH,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, card_index n i hi]

theorem exists_dual_vanishing (a b c : E) (habc : AffineIndependent ℝ ![a, b, c]) :
    ∃ ψ : Module.Dual ℝ E, ψ b - ψ a = 1 ∧ ψ c - ψ a = 0 := by
  have hnm : b - a ∉ Submodule.span ℝ {c - a} := by
    intro hm
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hm
    have := (affineIndependent_iff.1 habc) Finset.univ ![t - 1, 1, -t] (by
        simp [Fin.sum_univ_three]) (by
        simp only [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        have h' : b - a = t • (c - a) := ht.symm
        have : b = a + t • (c - a) := by rw [← h']; abel
        rw [this]
        module) 1 (Finset.mem_univ _)
    simp at this
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hnm inferInstance
  have hc : f (c - a) = 0 := by
    have : f (c - a) ∈ (Submodule.span ℝ {c - a}).map f :=
      ⟨c - a, Submodule.mem_span_singleton_self _, rfl⟩
    rw [hf2] at this
    exact (Submodule.mem_bot ℝ).1 this
  refine ⟨(f (b - a))⁻¹ • f, ?_, ?_⟩
  · have h : ((f (b - a))⁻¹ • f) b - ((f (b - a))⁻¹ • f) a = ((f (b - a))⁻¹ • f) (b - a) :=
      (map_sub _ _ _).symm
    rw [h, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf1
  · have h : ((f (b - a))⁻¹ • f) c - ((f (b - a))⁻¹ • f) a = ((f (b - a))⁻¹ • f) (c - a) :=
      (map_sub _ _ _).symm
    rw [h, LinearMap.smul_apply, smul_eq_mul, hc, mul_zero]

theorem eval_three (ψ : E → ℝ) (a b c : E) (k : Fin 3) :
    ψ (![a, b, c] k) = ψ a + (ψ b - ψ a) * (if k = 1 then 1 else 0) +
      (ψ c - ψ a) * (if k = 2 then 1 else 0) := by
  fin_cases k <;> simp

theorem modelB_full (a b c : E) (habc : AffineIndependent ℝ ![a, b, c]) (g : Fin 3 → Y)
    (hg01 : g 0 = g 1) (hg02 : g 0 ≠ g 2) (n i : ℕ) (hi : i ≤ n) :
    Module.finrank ℝ ((modelBRep ![a, b, c] n).fullRemainder i (modelBObs g n i)) =
      3 ^ i - 2 ^ i := by
  have hx : Function.Injective ![a, b, c] := habc.injective
  have hfac : (modelBRep ![a, b, c] n).ObservationFactors i (modelBObs g n i) := by
    intro ω ω' h
    funext j
    have : ![a, b, c] (ω j.1) = ![a, b, c] (ω' j.1) := congrFun h j
    show g (ω j.1) = g (ω' j.1)
    rw [hx this]
  have h := finrank_fullRemainder (modelBRep ![a, b, c] n) i (modelBObs g n i) hfac
  rw [card_reached _ hx n i hi, card_range_obs g hg01 hg02 n i hi] at h
  have h2 : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) i
  have h3 : (Module.finrank ℝ ((modelBRep ![a, b, c] n).fullRemainder i (modelBObs g n i)) : ℤ) =
      ((3 ^ i - 2 ^ i : ℕ) : ℤ) := by
    rw [h, Nat.cast_sub h2]
  exact_mod_cast h3

theorem modelB_affine (a b c : E) (habc : AffineIndependent ℝ ![a, b, c]) (g : Fin 3 → Y)
    (hg01 : g 0 = g 1) (hg02 : g 0 ≠ g 2) (n i : ℕ) (hi : i ≤ n) :
    Module.finrank ℝ ((modelBRep ![a, b, c] n).affineRemainder i (modelBObs g n i)) = i := by
  classical
  obtain ⟨ψ₀, hψb, hψc⟩ := exists_dual_vanishing a b c habc
  let X := modelBRep ![a, b, c] n
  let S := {j : Fin n // j.val < i}
  let bf : S → (Fin n → Fin 3) → ℝ := fun j ω => if ω j.1 = 1 then 1 else 0
  let cf : S → (Fin n → Fin 3) → ℝ := fun j ω => if ω j.1 = 2 then 1 else 0
  let B := P03.fiberSpace (modelBObs g n i)
  let V := Submodule.span ℝ (Set.range bf)
  have hone : (1 : (Fin n → Fin 3) → ℝ) ∈ B := fun _ _ _ => rfl
  have hcf : ∀ j, cf j ∈ B := by
    intro j ω ω' h
    have h1 : g (ω j.1) = g (ω' j.1) := congrFun h j
    show (if ω j.1 = 2 then (1 : ℝ) else 0) = if ω' j.1 = 2 then 1 else 0
    have hk : ∀ k k' : Fin 3, g k = g k' → (k = 2 ↔ k' = 2) := by
      intro k k' hkk
      fin_cases k <;> fin_cases k' <;> simp_all
    simp only [(hk _ _ h1)]
  -- the readings of the prefix are in `B ⊔ V`
  have hL : X.linearReadings i ≤ B ⊔ V := by
    apply Submodule.span_le.2
    rintro f ⟨φ, rfl⟩
    let ψ : S → E → ℝ := fun j y => φ (Pi.single j y)
    have key : ∀ ω, X.coordinateFunction i φ ω =
        ∑ j : S, (ψ j a + (ψ j b - ψ j a) * bf j ω + (ψ j c - ψ j a) * cf j ω) := by
      intro ω
      have h1 : X.coordinateFunction i φ ω = φ (X.prefixMap i ω) := rfl
      rw [h1]
      conv_lhs => rw [← Finset.univ_sum_single (X.prefixMap i ω)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show ψ j (![a, b, c] (ω j.1)) = _
      rw [eval_three (ψ j) a b c (ω j.1)]
    have hu : (∑ j : S, (ψ j a) • (1 : (Fin n → Fin 3) → ℝ) +
        ∑ j : S, (ψ j c - ψ j a) • cf j) ∈ B := by
      refine B.add_mem (B.sum_mem fun j _ => B.smul_mem _ hone)
        (B.sum_mem fun j _ => B.smul_mem _ (hcf j))
    have hv : (∑ j : S, (ψ j b - ψ j a) • bf j) ∈ V :=
      V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have : X.coordinateFunction i φ =
        (∑ j : S, (ψ j a) • (1 : (Fin n → Fin 3) → ℝ) + ∑ j : S, (ψ j c - ψ j a) • cf j) +
          ∑ j : S, (ψ j b - ψ j a) • bf j := by
      funext ω
      rw [key]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this]
    exact Submodule.add_mem_sup hu hv
  -- the indicators of `b` are affine readings
  have hbM : ∀ j, bf j ∈ X.affineReadings i := by
    intro j
    let Φ : Module.Dual ℝ (PrefixState (fun _ : Fin n => E) i) :=
      ψ₀.comp (LinearMap.proj (R := ℝ) (φ := fun _ : S => E) j)
    have hΦ : X.coordinateFunction i Φ = ψ₀ a • (1 : (Fin n → Fin 3) → ℝ) + bf j := by
      funext ω
      show ψ₀ (![a, b, c] (ω j.1)) = _
      rw [eval_three (fun y => ψ₀ y) a b c (ω j.1), hψb, hψc]
      simp [bf]
    have h1 : bf j = X.coordinateFunction i Φ - ψ₀ a • (1 : (Fin n → Fin 3) → ℝ) := by
      rw [hΦ]; abel
    rw [h1]
    rw [affineReadings_eq_sup]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨Φ, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have hMB : X.affineReadings i ⊔ B = V ⊔ B := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rw [affineReadings_eq_sup]
      refine sup_le ?_ ?_
      · exact (Submodule.span_le.2 (by
          intro f hf
          rw [Set.mem_singleton_iff] at hf
          subst hf
          exact hone)).trans le_sup_right
      · exact hL.trans (sup_le le_sup_right le_sup_left)
    · refine sup_le ?_ le_sup_right
      exact (Submodule.span_le.2 (by
        rintro f ⟨j, rfl⟩
        exact hbM j)).trans le_sup_left
  have hrem : X.affineRemainder i (modelBObs g n i) = V.map B.mkQ := by
    unfold Representation.affineRemainder
    change (X.affineReadings i ⊔ B).map B.mkQ = _
    rw [hMB]
    exact map_sup_mkQ B V
  have hli : LinearIndependent ℝ (fun j : S => B.mkQ (bf j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum j₀
    have hmem : (∑ j : S, c j • bf j) ∈ B := by
      have h0 : B.mkQ (∑ j : S, c j • bf j) = 0 := by
        rw [map_sum]
        simpa only [map_smul] using hsum
      have : (∑ j : S, c j • bf j) ∈ LinearMap.ker B.mkQ := h0
      rwa [Submodule.ker_mkQ] at this
    let ω0 : Fin n → Fin 3 := fun _ => 0
    let ω1 : Fin n → Fin 3 := Function.update ω0 j₀.1 1
    have hobs : modelBObs g n i ω0 = modelBObs g n i ω1 := by
      funext j
      show g (ω0 j.1) = g (ω1 j.1)
      by_cases hj : j.1 = j₀.1
      · have : ω1 j.1 = 1 := by simp only [ω1, hj, Function.update_self]
        rw [this]
        exact hg01
      · have : ω1 j.1 = ω0 j.1 := by simp only [ω1, Function.update_of_ne hj]
        rw [this]
    have h01 := hmem ω0 ω1 hobs
    have e0 : (∑ j : S, c j • bf j) ω0 = 0 := by
      simp [bf, ω0, Finset.sum_apply]
    have e1 : (∑ j : S, c j • bf j) ω1 = c j₀ := by
      rw [Finset.sum_apply, Finset.sum_eq_single j₀]
      · simp [bf, ω1]
      · intro j _ hj
        have : j.1 ≠ j₀.1 := fun h => hj (Subtype.ext h)
        simp [bf, ω1, Function.update_of_ne this, ω0]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e0, e1] at h01
    exact h01.symm
  rw [hrem, Submodule.map_span, ← Set.range_comp]
  exact (finrank_span_eq_card (b := B.mkQ ∘ bf) hli).trans (card_index n i hi)

end ModelB

theorem tendsto_ratio :
    Filter.Tendsto (fun i : ℕ => (i : ℝ) / ((3 : ℝ) ^ i - 2 ^ i)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun i : ℕ => 3 * ((i : ℝ) ^ 1 / 3 ^ i)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)).const_mul 3
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have : (2 : ℝ) ^ i ≤ 3 ^ i := by gcongr; norm_num
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 this)
  · filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : (2 : ℝ) ^ k ≤ 3 ^ k := by gcongr; norm_num
    have h3 : (3 : ℝ) ^ (k + 1) / 3 ≤ 3 ^ (k + 1) - 2 ^ (k + 1) := by
      rw [pow_succ, pow_succ]
      nlinarith
    have hpos : (0 : ℝ) < 3 ^ (k + 1) / 3 := by positivity
    calc ((k + 1 : ℕ) : ℝ) / (3 ^ (k + 1) - 2 ^ (k + 1))
        ≤ ((k + 1 : ℕ) : ℝ) / (3 ^ (k + 1) / 3) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos h3
      _ = 3 * (((k + 1 : ℕ) : ℝ) ^ 1 / 3 ^ (k + 1)) := by field_simp; ring

end

end LTIntRelease.LTInt.Ch3
