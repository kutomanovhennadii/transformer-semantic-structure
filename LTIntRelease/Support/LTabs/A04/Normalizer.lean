/- Shared formal support for the paper results.
In the paper: Section 1.2.
Related paper statements: Definition 13. -/
import LTIntRelease.Support.LTabs.A04.FiniteTanh

/-! Normalizers of general form: arbitrary maps from scores to probability rows.
Softmax, hardmax, sparsemax, entmax are instances; weights may vanish. -/

namespace LTIntRelease.LTabs.A04
open scoped BigOperators Topology
open Finset Filter
noncomputable section

/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
structure Normalizer (J : Type*) [Fintype J] where
  row : (J → ℝ) → J → ℝ
  nonneg : ∀ s j, 0 ≤ row s j
  total : ∀ s, ∑ j, row s j = 1

namespace Normalizer
variable {J : Type*} [Fintype J] [DecidableEq J]

/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
/-- Permuting the candidates permutes the weights. -/
def Symmetric (N : Normalizer J) : Prop :=
  ∀ (π : Equiv.Perm J) (s : J → ℝ) (j : J), N.row (s ∘ π) j = N.row s (π j)

/-- Candidates that lag the best score by at least `Δ` carry total weight at most `ε`. -/
def Concentrated (N : Normalizer J) (Δ ε : ℝ) : Prop :=
  ∀ (s : J → ℝ) (m : ℝ), (∀ j, s j ≤ m) → (∃ j, s j = m) →
    ∑ j ∈ univ.filter (fun j => s j ≤ m - Δ), N.row s j ≤ ε

/-- `ℓ∞ → ℓ1` sensitivity with constant `κ`. -/
def Sensitive (N : Normalizer J) (κ : ℝ) : Prop :=
  ∀ (s s' : J → ℝ) (d : ℝ), (∀ j, |s j - s' j| ≤ d) →
    ∑ j, |N.row s j - N.row s' j| ≤ κ * d

theorem equal_scores (N : Normalizer J) (hN : N.Symmetric) (s : J → ℝ) {j k : J}
    (h : s j = s k) : N.row s j = N.row s k := by
  have e : s ∘ Equiv.swap j k = s := by
    funext i
    by_cases h1 : i = j
    · subst h1; simp [h]
    · by_cases h2 : i = k
      · subst h2; simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have := hN (Equiv.swap j k) s j
  rw [e, Equiv.swap_apply_left] at this
  exact this

theorem constant_scores (N : Normalizer J) (hN : N.Symmetric) (c : ℝ) (j : J) :
    N.row (fun _ => c) j = 1 / Fintype.card J := by
  have hall : ∀ k, N.row (fun _ => c) k = N.row (fun _ => c) j :=
    fun k => N.equal_scores hN _ rfl
  have ht := N.total (fun _ => c)
  rw [Finset.sum_congr rfl (fun k _ => hall k), Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at ht
  have hc : (Fintype.card J : ℝ) ≠ 0 := by
    have : Nonempty J := ⟨j⟩
    exact_mod_cast Fintype.card_ne_zero
  field_simp
  linarith

omit [DecidableEq J] in
theorem row_le_one (N : Normalizer J) (s : J → ℝ) (j : J) : N.row s j ≤ 1 := by
  rw [← N.total s]
  exact Finset.single_le_sum (fun k _ => N.nonneg s k) (mem_univ j)

omit [DecidableEq J] in
theorem prob (N : Normalizer J) (s : J → ℝ) : ProbRow univ (N.row s) :=
  ⟨fun j _ => N.nonneg s j, N.total s⟩

/-- Weight of a leader whose competitors all lag by at least `Δ`. -/
theorem leader_weight (N : Normalizer J) {Δ ε : ℝ} (hΔ : 0 < Δ) (hc : N.Concentrated Δ ε)
    (s : J → ℝ) (t : J) (h : ∀ j, j ≠ t → s j + Δ ≤ s t) : 1 - ε ≤ N.row s t := by
  have hmax : ∀ j, s j ≤ s t := by
    intro j
    by_cases hj : j = t
    · rw [hj]
    · linarith [h j hj]
  have hf : univ.filter (fun j => s j ≤ s t - Δ) = univ.erase t := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro hj rfl
      linarith
    · intro hj
      linarith [h j hj]
  have hb := hc s (s t) hmax ⟨t, rfl⟩
  rw [hf] at hb
  have ht := N.total s
  rw [← Finset.add_sum_erase univ _ (mem_univ t)] at ht
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Selection error of the aggregate. -/
theorem leader_aggregate (N : Normalizer J) {Δ ε D : ℝ} (hΔ : 0 < Δ) (hc : N.Concentrated Δ ε)
    (s : J → ℝ) (t : J) (h : ∀ j, j ≠ t → s j + Δ ≤ s t) (v : J → V)
    (hD : ∀ j, ‖v j - v t‖ ≤ D) (hD0 : 0 ≤ D) :
    ‖∑ j, N.row s j • v j - v t‖ ≤ ε * D := by
  have e : ∑ j, N.row s j • v j - v t = ∑ j ∈ univ.erase t, N.row s j • (v j - v t) := by
    have h1 : v t = ∑ j, N.row s j • v t := by rw [← Finset.sum_smul, N.total, one_smul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    rw [← Finset.add_sum_erase univ _ (mem_univ t)]
    simp
  have hw := N.leader_weight hΔ hc s t h
  have ht := N.total s
  rw [← Finset.add_sum_erase univ _ (mem_univ t)] at ht
  have hsum : ∑ j ∈ univ.erase t, N.row s j ≤ ε := by linarith
  rw [e]
  calc ‖∑ j ∈ univ.erase t, N.row s j • (v j - v t)‖
      ≤ ∑ j ∈ univ.erase t, N.row s j * D := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [norm_smul, Real.norm_of_nonneg (N.nonneg s j)]
        exact mul_le_mul_of_nonneg_left (hD j) (N.nonneg s j)
    _ = (∑ j ∈ univ.erase t, N.row s j) * D := by rw [Finset.sum_mul]
    _ ≤ ε * D := mul_le_mul_of_nonneg_right hsum hD0

/-! ### Symmetrization -/

/-- Average of a normalizer over all permutations of the candidates. -/
def symm (N : Normalizer J) : Normalizer J where
  row s j := (∑ π : Equiv.Perm J, N.row (s ∘ π) (π.symm j)) / Fintype.card (Equiv.Perm J)
  nonneg s j := div_nonneg (Finset.sum_nonneg (fun π _ => N.nonneg _ _)) (Nat.cast_nonneg _)
  total s := by
    have hc : (Fintype.card (Equiv.Perm J) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ π : Equiv.Perm J, ∑ j, N.row (s ∘ π) (π.symm j) = 1 := by
      intro π
      rw [Equiv.sum_comp π.symm (fun i => N.row (s ∘ π) i), N.total]
    rw [Finset.sum_congr rfl (fun π _ => this π), Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      div_self hc]

theorem symm_row (N : Normalizer J) (s : J → ℝ) (j : J) :
    N.symm.row s j = (∑ π : Equiv.Perm J, N.row (s ∘ π) (π.symm j)) / Fintype.card (Equiv.Perm J) := rfl

theorem symm_symmetric (N : Normalizer J) : N.symm.Symmetric := by
  intro σ s j
  rw [symm_row, symm_row]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ : Equiv.Perm J => N.row (s ∘ ρ) (ρ.symm (σ j)))]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  have h1 : (s ∘ σ) ∘ π = s ∘ (Equiv.mulLeft σ π : Equiv.Perm J) := by
    funext i; rfl
  have h2 : (Equiv.mulLeft σ π : Equiv.Perm J).symm (σ j) = π.symm j := by
    show (σ * π)⁻¹ (σ j) = π⁻¹ j
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_apply_self]
  rw [h1, h2]

theorem symm_concentrated (N : Normalizer J) {Δ ε : ℝ} (hc : N.Concentrated Δ ε) :
    N.symm.Concentrated Δ ε := by
  intro s m hm hex
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm J) := by exact_mod_cast Fintype.card_pos
  simp only [symm_row]
  rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hcard]
  have key : ∀ π : Equiv.Perm J,
      ∑ j ∈ univ.filter (fun j => s j ≤ m - Δ), N.row (s ∘ π) (π.symm j) ≤ ε := by
    intro π
    have e : ∑ j ∈ univ.filter (fun j => s j ≤ m - Δ), N.row (s ∘ π) (π.symm j) =
        ∑ i ∈ univ.filter (fun i => (s ∘ π) i ≤ m - Δ), N.row (s ∘ π) i := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Equiv.sum_comp π (fun j => if s j ≤ m - Δ then N.row (s ∘ π) (π.symm j) else 0)]
      simp
    rw [e]
    obtain ⟨j, hj⟩ := hex
    exact hc (s ∘ π) m (fun i => hm _) ⟨π.symm j, by simp [hj]⟩
  calc ∑ π : Equiv.Perm J, ∑ j ∈ univ.filter (fun j => s j ≤ m - Δ), N.row (s ∘ π) (π.symm j)
      ≤ ∑ _π : Equiv.Perm J, ε := Finset.sum_le_sum (fun π _ => key π)
    _ = ε * Fintype.card (Equiv.Perm J) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

theorem symm_sensitive (N : Normalizer J) {κ : ℝ} (hκ : N.Sensitive κ) : N.symm.Sensitive κ := by
  intro s s' d hd
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm J) := by exact_mod_cast Fintype.card_pos
  have key : ∀ π : Equiv.Perm J,
      ∑ j, |N.row (s ∘ π) (π.symm j) - N.row (s' ∘ π) (π.symm j)| ≤ κ * d := by
    intro π
    rw [Equiv.sum_comp π.symm (fun i => |N.row (s ∘ π) i - N.row (s' ∘ π) i|)]
    exact hκ _ _ d (fun i => hd _)
  have hj : ∀ j, |N.symm.row s j - N.symm.row s' j| ≤
      (∑ π : Equiv.Perm J, |N.row (s ∘ π) (π.symm j) - N.row (s' ∘ π) (π.symm j)|) /
        Fintype.card (Equiv.Perm J) := by
    intro j
    rw [symm_row, symm_row, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard.le
  calc ∑ j, |N.symm.row s j - N.symm.row s' j|
      ≤ ∑ j, (∑ π : Equiv.Perm J, |N.row (s ∘ π) (π.symm j) - N.row (s' ∘ π) (π.symm j)|) /
          Fintype.card (Equiv.Perm J) := Finset.sum_le_sum (fun j _ => hj j)
    _ = (∑ π : Equiv.Perm J, ∑ j, |N.row (s ∘ π) (π.symm j) - N.row (s' ∘ π) (π.symm j)|) /
          Fintype.card (Equiv.Perm J) := by rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _π : Equiv.Perm J, κ * d) / Fintype.card (Equiv.Perm J) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun π _ => key π)) hcard.le
    _ = κ * d := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        field_simp

/-! ### The ladder -/

section Ladder
variable {n : ℕ} {size : Fin (n + 1) → Bool → ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Candidates: groups `(i, c)` of prescribed sizes and extra candidates `E`. -/
abbrev Ladder (n : ℕ) (size : Fin (n + 1) → Bool → ℕ) (E : Type*) :=
  (Σ p : Fin (n + 1) × Bool, Fin (size p.1 p.2)) ⊕ E

def ladderBase (η : ℝ) : Ladder n size E → ℝ
  | Sum.inl x => -(2 * ((x.1.1 : ℕ) : ℝ)) * η
  | Sum.inr _ => -(2 * ((n : ℝ) + 1) + 1) * η

def ladderShift (η : ℝ) : Ladder n size E → ℝ
  | Sum.inl x => -(2 * ((x.1.1 : ℕ) : ℝ)) * η + (if x.1.2 then -η else η)
  | Sum.inr _ => -(2 * ((n : ℝ) + 1) + 1) * η

def groupMass (a : Ladder n size E → ℝ) (i : Fin (n + 1)) (c : Bool) : ℝ :=
  ∑ x : Fin (size i c), a (Sum.inl ⟨(i, c), x⟩)

omit [DecidableEq E] in
theorem ladder_total (a : Ladder n size E → ℝ) :
    ∑ j, a j = ∑ i, groupMass a i false + ∑ i, groupMass a i true + ∑ e, a (Sum.inr e) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, groupMass]
  ring

omit [DecidableEq E] in
theorem ladder_l1 (a b : Ladder n size E → ℝ) (ha : ∑ j, a j = 1) (hb : ∑ j, b j = 1) :
    2 * (∑ i, groupMass a i true - ∑ i, groupMass b i true) ≤ ∑ j, |a j - b j| := by
  rw [ladder_total] at ha hb
  rw [ladder_total (fun j => |a j - b j|)]
  have h1 : ∑ i, groupMass a i true - ∑ i, groupMass b i true ≤
      ∑ i, groupMass (fun j => |a j - b j|) i true := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold groupMass
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun x _ => le_abs_self _)
  have h2 : ∑ i, groupMass b i false - ∑ i, groupMass a i false ≤
      ∑ i, groupMass (fun j => |a j - b j|) i false := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold groupMass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    show _ ≤ |a _ - b _|
    rw [abs_sub_comm]
    exact le_abs_self _
  have h3 : ∑ e, b (Sum.inr e) - ∑ e, a (Sum.inr e) ≤ ∑ e, |a (Sum.inr e) - b (Sum.inr e)| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

theorem groupMass_ratio (N : Normalizer (Ladder n size E)) (hN : N.Symmetric) (s : Ladder n size E → ℝ)
    (i i' : Fin (n + 1)) (c c' : Bool) (b v : ℝ) (h1 : 1 ≤ size i c)
    (hs : ∀ x, s (Sum.inl ⟨(i, c), x⟩) = v) (hs' : ∀ x, s (Sum.inl ⟨(i', c'), x⟩) = v)
    (hsize : b * size i c ≤ size i' c') :
    b * groupMass (N.row s) i c ≤ groupMass (N.row s) i' c' := by
  set w := N.row s (Sum.inl ⟨(i, c), ⟨0, h1⟩⟩)
  have hw : 0 ≤ w := N.nonneg _ _
  have e1 : groupMass (N.row s) i c = size i c * w := by
    unfold groupMass
    rw [Finset.sum_congr rfl (fun x _ => N.equal_scores hN s ((hs x).trans (hs ⟨0, h1⟩).symm)),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have e2 : groupMass (N.row s) i' c' = size i' c' * w := by
    unfold groupMass
    rw [Finset.sum_congr rfl (fun x _ => N.equal_scores hN s ((hs' x).trans (hs ⟨0, h1⟩).symm)),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [e1, e2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsize hw

omit [DecidableEq E] in
theorem groupMass_nonneg (N : Normalizer (Ladder n size E)) (s : Ladder n size E → ℝ) (i : Fin (n + 1))
    (c : Bool) : 0 ≤ groupMass (N.row s) i c := Finset.sum_nonneg (fun _ _ => N.nonneg _ _)

omit [DecidableEq E] in
/-- Weight of the extra candidates in the base configuration. -/
theorem base_extra (N : Normalizer (Ladder n size E)) {Δ ε η : ℝ} (hc : N.Concentrated Δ ε) (hη : 0 < η)
    (hΔ : Δ = 2 * ((n : ℝ) + 1) * η) (h0 : 1 ≤ size 0 false) :
    ∑ e, N.row (ladderBase η) (Sum.inr e : Ladder n size E) ≤ ε := by
  have hb := hc (ladderBase η) 0 (by
    rintro (⟨⟨i, c⟩, x⟩ | e)
    · show -(2 * ((i : ℕ) : ℝ)) * η ≤ 0
      have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · show -(2 * ((n : ℝ) + 1) + 1) * η ≤ 0
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith) ⟨Sum.inl ⟨(0, false), ⟨0, h0⟩⟩, by simp [ladderBase]⟩
  refine le_trans ?_ hb
  have e1 : ∑ e, N.row (ladderBase η) (Sum.inr e : Ladder n size E) =
      ∑ j ∈ univ.map ⟨fun e : E => (Sum.inr e : Ladder n size E), Sum.inr_injective⟩,
        N.row (ladderBase η) j := by
    rw [Finset.sum_map]
    rfl
  rw [e1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => N.nonneg _ _)
  intro j hj
  rw [Finset.mem_map] at hj
  obtain ⟨e, _, rfl⟩ := hj
  simp only [mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  show -(2 * ((n : ℝ) + 1) + 1) * η ≤ 0 - Δ
  rw [hΔ]
  linarith

omit [DecidableEq E] in
/-- Weight of the last odd group in the shifted configuration. -/
theorem shift_last (N : Normalizer (Ladder n size E)) {Δ ε η : ℝ} (hc : N.Concentrated Δ ε) (hη : 0 < η)
    (hΔ : Δ = 2 * ((n : ℝ) + 1) * η) (h0 : 1 ≤ size 0 false) :
    groupMass (N.row (ladderShift η)) (Fin.last n) true ≤ ε := by
  have hb := hc (ladderShift η) η (by
    rintro (⟨⟨i, c⟩, x⟩ | e)
    · show -(2 * ((i : ℕ) : ℝ)) * η + (if c then -η else η) ≤ η
      have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      cases c
      · simp only [Bool.false_eq_true, if_false]; nlinarith
      · simp only [if_true]; nlinarith
    · show -(2 * ((n : ℝ) + 1) + 1) * η ≤ η
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith) ⟨Sum.inl ⟨(0, false), ⟨0, h0⟩⟩, by simp [ladderShift]⟩
  refine le_trans ?_ hb
  have hinj : Function.Injective (fun x : Fin (size (Fin.last n) true) =>
      (Sum.inl ⟨(Fin.last n, true), x⟩ : Ladder n size E)) := by
    intro x y h
    simpa using h
  have e1 : groupMass (N.row (ladderShift η)) (Fin.last n) true =
      ∑ j ∈ univ.map ⟨fun x : Fin (size (Fin.last n) true) =>
        (Sum.inl ⟨(Fin.last n, true), x⟩ : Ladder n size E), hinj⟩, N.row (ladderShift η) j := by
    rw [Finset.sum_map]
    rfl
  rw [e1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => N.nonneg _ _)
  intro j hj
  rw [Finset.mem_map] at hj
  obtain ⟨x, _, rfl⟩ := hj
  simp only [mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  show -(2 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℝ)) * η + (if true then -η else η) ≤ η - Δ
  rw [hΔ, Fin.val_last]
  simp only [if_true]
  linarith

omit [Fintype E] [DecidableEq E] in
theorem ladder_close (η : ℝ) (hη : 0 < η) (j : Ladder n size E) :
    |ladderBase η j - ladderShift η j| ≤ η := by
  rcases j with ⟨⟨i, c⟩, x⟩ | e
  · show |-(2 * ((i : ℕ) : ℝ)) * η - (-(2 * ((i : ℕ) : ℝ)) * η + (if c then -η else η))| ≤ η
    cases c
    · simp [abs_of_pos hη]
    · simp [abs_of_pos hη]
  · show |-(2 * ((n : ℝ) + 1) + 1) * η - -(2 * ((n : ℝ) + 1) + 1) * η| ≤ η
    simp [hη.le]

/-- Two configurations at distance `η = Δ / (2 (n + 1))` with far weights; `X` bounds the weight of the
extra candidates in the base configuration (`X = ε` in general, `X = 0` when there are none). -/
theorem ladder_pair_symmetric (N : Normalizer (Ladder n size E)) (hN : N.Symmetric) {Δ ε b X : ℝ}
    (hc : N.Concentrated Δ ε) (hΔ : 0 < Δ) (hb : 1 < b)
    (h1 : ∀ i, b * size i false ≤ size i true)
    (h2 : ∀ i : Fin n, b * size i.castSucc true ≤ size i.succ false)
    (hpos : ∀ i c, 1 ≤ size i c)
    (hX : ∑ e, N.row (ladderBase (Δ / (2 * ((n : ℝ) + 1)))) (Sum.inr e : Ladder n size E) ≤ X) :
    2 * ((b - 1 - b * ε - b * X) / (b + 1)) ≤
      ∑ j, |N.row (ladderBase (Δ / (2 * ((n : ℝ) + 1)))) j - N.row (ladderShift (Δ / (2 * ((n : ℝ) + 1)))) j| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set η := Δ / (2 * ((n : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hΔη : Δ = 2 * ((n : ℝ) + 1) * η := by rw [hηdef]; field_simp
  set s := ladderBase (n := n) (size := size) (E := E) η
  set s' := ladderShift (n := n) (size := size) (E := E) η
  -- base configuration: odd groups outweigh even ones
  have hbase : b * ∑ i, groupMass (N.row s) i false ≤ ∑ i, groupMass (N.row s) i true := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact groupMass_ratio N hN s i i false true b (-(2 * ((i : ℕ) : ℝ)) * η) (hpos i false)
      (fun x => rfl) (fun x => rfl) (h1 i)
  have htot := N.total s
  rw [ladder_total] at htot
  -- shifted configuration
  have hshift : b * ∑ i : Fin n, groupMass (N.row s') i.castSucc true ≤
      ∑ i : Fin n, groupMass (N.row s') i.succ false := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine groupMass_ratio N hN s' i.castSucc i.succ true false b (-(2 * ((i : ℕ) : ℝ)) * η - η)
      (hpos _ _) (fun x => ?_) (fun x => ?_) (h2 i)
    · show -(2 * (((i.castSucc : Fin (n + 1)) : ℕ) : ℝ)) * η + (if true then -η else η) = _
      simp only [Fin.coe_castSucc, if_true]
      ring
    · show -(2 * (((i.succ : Fin (n + 1)) : ℕ) : ℝ)) * η + (if false then -η else η) = _
      simp only [Fin.val_succ, Bool.false_eq_true, if_false]
      push_cast
      ring
  have htot' := N.total s'
  rw [ladder_total] at htot'
  have hlast := shift_last N hc hη hΔη (hpos 0 false)
  have e1 : ∑ i, groupMass (N.row s') i true =
      ∑ i : Fin n, groupMass (N.row s') i.castSucc true + groupMass (N.row s') (Fin.last n) true :=
    Fin.sum_univ_castSucc _
  have e2 : ∑ i, groupMass (N.row s') i false =
      groupMass (N.row s') 0 false + ∑ i : Fin n, groupMass (N.row s') i.succ false :=
    Fin.sum_univ_succ _
  have hz := groupMass_nonneg N s' 0 false
  have hx' : 0 ≤ ∑ e, N.row s' (Sum.inr e) := Finset.sum_nonneg (fun _ _ => N.nonneg _ _)
  have hdiff := ladder_l1 (N.row s) (N.row s') (N.total s) (N.total s')
  set A := ∑ i, groupMass (N.row s) i true
  set B := ∑ i, groupMass (N.row s) i false
  set A' := ∑ i, groupMass (N.row s') i true
  set B' := ∑ i, groupMass (N.row s') i false
  set Y := ∑ i : Fin n, groupMass (N.row s') i.castSucc true
  set L := groupMass (N.row s') (Fin.last n) true
  have hb1 : 0 < b + 1 := by linarith
  have hA : b * (1 - X) ≤ (b + 1) * A := by
    have : 1 - X ≤ B + A := by linarith
    nlinarith
  have hA' : (b + 1) * A' ≤ 1 + b * ε := by
    have h3 : b * Y ≤ B' := by linarith
    have h4 : b * L ≤ b * ε := mul_le_mul_of_nonneg_left hlast (by linarith)
    have h5 : b * A' = b * Y + b * L := by rw [e1]; ring
    linarith
  have hfin : (b - 1 - b * ε - b * X) / (b + 1) ≤ A - A' := by
    rw [div_le_iff₀ hb1]
    nlinarith
  linarith

theorem exists_permuted_pair {J : Type*} [Fintype J] [DecidableEq J] (N : Normalizer J) (s s' : J → ℝ) :
    ∃ π : Equiv.Perm J, ∑ j, |N.symm.row s j - N.symm.row s' j| ≤
      ∑ j, |N.row (s ∘ π) j - N.row (s' ∘ π) j| := by
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm J) := by exact_mod_cast Fintype.card_pos
  by_contra hno
  push_neg at hno
  set T := ∑ j, |N.symm.row s j - N.symm.row s' j|
  have hj : ∀ j, |N.symm.row s j - N.symm.row s' j| ≤
      (∑ π : Equiv.Perm J, |N.row (s ∘ π) (π.symm j) - N.row (s' ∘ π) (π.symm j)|) /
        Fintype.card (Equiv.Perm J) := by
    intro j
    rw [symm_row, symm_row, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard.le
  have hT : T ≤ (∑ π : Equiv.Perm J, ∑ j, |N.row (s ∘ π) j - N.row (s' ∘ π) j|) /
      Fintype.card (Equiv.Perm J) := by
    calc T ≤ ∑ j, (∑ π : Equiv.Perm J, |N.row (s ∘ π) (π.symm j) - N.row (s' ∘ π) (π.symm j)|) /
          Fintype.card (Equiv.Perm J) := Finset.sum_le_sum (fun j _ => hj j)
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun π _ => ?_)
        exact Equiv.sum_comp π.symm (fun i => |N.row (s ∘ π) i - N.row (s' ∘ π) i|)
  have hlt : ∑ π : Equiv.Perm J, ∑ j, |N.row (s ∘ π) j - N.row (s' ∘ π) j| <
      ∑ _π : Equiv.Perm J, T := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun π _ => hno π)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
  rw [le_div_iff₀ hcard] at hT
  linarith

/-- The pair for an arbitrary normalizer. -/
theorem ladder_pair (N : Normalizer (Ladder n size E)) {Δ ε b : ℝ}
    (hc : N.Concentrated Δ ε) (hΔ : 0 < Δ) (hb : 1 < b)
    (h1 : ∀ i, b * size i false ≤ size i true)
    (h2 : ∀ i : Fin n, b * size i.castSucc true ≤ size i.succ false)
    (hpos : ∀ i c, 1 ≤ size i c) :
    ∃ s s' : Ladder n size E → ℝ, (∀ j, |s j - s' j| ≤ Δ / (2 * ((n : ℝ) + 1))) ∧
      2 * ((b - 1 - 2 * b * ε) / (b + 1)) ≤ ∑ j, |N.row s j - N.row s' j| := by
  have hη : 0 < Δ / (2 * ((n : ℝ) + 1)) := by positivity
  have h := ladder_pair_symmetric N.symm N.symm_symmetric (N.symm_concentrated hc) hΔ hb h1 h2 hpos
    (base_extra N.symm (N.symm_concentrated hc) hη (by field_simp) (hpos 0 false))
  have e : b - 1 - b * ε - b * ε = b - 1 - 2 * b * ε := by ring
  rw [e] at h
  obtain ⟨π, hπ⟩ := exists_permuted_pair N (ladderBase (Δ / (2 * ((n : ℝ) + 1))))
    (ladderShift (Δ / (2 * ((n : ℝ) + 1))))
  exact ⟨_, _, fun j => ladder_close _ hη _, h.trans hπ⟩

theorem ladder_pair_tight [IsEmpty E] (N : Normalizer (Ladder n size E)) {Δ ε b : ℝ}
    (hc : N.Concentrated Δ ε) (hΔ : 0 < Δ) (hb : 1 < b)
    (h1 : ∀ i, b * size i false ≤ size i true)
    (h2 : ∀ i : Fin n, b * size i.castSucc true ≤ size i.succ false)
    (hpos : ∀ i c, 1 ≤ size i c) :
    ∃ s s' : Ladder n size E → ℝ, (∀ j, |s j - s' j| ≤ Δ / (2 * ((n : ℝ) + 1))) ∧
      2 * ((b - 1 - b * ε) / (b + 1)) ≤ ∑ j, |N.row s j - N.row s' j| := by
  have hη : 0 < Δ / (2 * ((n : ℝ) + 1)) := by positivity
  have h := ladder_pair_symmetric N.symm N.symm_symmetric (N.symm_concentrated hc) hΔ hb h1 h2 hpos
    (X := 0) (by simp)
  have e : b - 1 - b * ε - b * 0 = b - 1 - b * ε := by ring
  rw [e] at h
  obtain ⟨π, hπ⟩ := exists_permuted_pair N (ladderBase (Δ / (2 * ((n : ℝ) + 1))))
    (ladderShift (Δ / (2 * ((n : ℝ) + 1))))
  exact ⟨_, _, fun j => ladder_close _ hη _, h.trans hπ⟩

/-- Sensitivity against separation. -/
theorem ladder_bound (N : Normalizer (Ladder n size E)) {Δ ε κ b : ℝ}
    (hc : N.Concentrated Δ ε) (hκ : N.Sensitive κ) (hΔ : 0 < Δ) (hb : 1 < b)
    (h1 : ∀ i, b * size i false ≤ size i true)
    (h2 : ∀ i : Fin n, b * size i.castSucc true ≤ size i.succ false)
    (hpos : ∀ i c, 1 ≤ size i c) :
    4 * ((n : ℝ) + 1) * ((b - 1 - 2 * b * ε) / (b + 1)) ≤ κ * Δ := by
  obtain ⟨s, s', hd, hs⟩ := ladder_pair N hc hΔ hb h1 h2 hpos
  have h := hs.trans (hκ s s' _ hd)
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have h' := mul_le_mul_of_nonneg_left h hn.le
  have e : 2 * ((n : ℝ) + 1) * (κ * (Δ / (2 * ((n : ℝ) + 1)))) = κ * Δ := by field_simp
  rw [e] at h'
  linarith

theorem ladder_bound_tight [IsEmpty E] (N : Normalizer (Ladder n size E)) {Δ ε κ b : ℝ}
    (hc : N.Concentrated Δ ε) (hκ : N.Sensitive κ) (hΔ : 0 < Δ) (hb : 1 < b)
    (h1 : ∀ i, b * size i false ≤ size i true)
    (h2 : ∀ i : Fin n, b * size i.castSucc true ≤ size i.succ false)
    (hpos : ∀ i c, 1 ≤ size i c) :
    4 * ((n : ℝ) + 1) * ((b - 1 - b * ε) / (b + 1)) ≤ κ * Δ := by
  obtain ⟨s, s', hd, hs⟩ := ladder_pair_tight N hc hΔ hb h1 h2 hpos
  have h := hs.trans (hκ s s' _ hd)
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have h' := mul_le_mul_of_nonneg_left h hn.le
  have e : 2 * ((n : ℝ) + 1) * (κ * (Δ / (2 * ((n : ℝ) + 1)))) = κ * Δ := by field_simp
  rw [e] at h'
  linarith

end Ladder

/-! ### Arbitrary candidate sets -/

section Dyadic
variable {J K : Type*} [Fintype J] [Fintype K]

def transport (N : Normalizer J) (e : K ≃ J) : Normalizer K where
  row s k := N.row (s ∘ e.symm) (e k)
  nonneg s k := N.nonneg _ _
  total s := by rw [Equiv.sum_comp e (fun j => N.row (s ∘ e.symm) j), N.total]

theorem transport_concentrated (N : Normalizer J) (e : K ≃ J) {Δ ε : ℝ} (hc : N.Concentrated Δ ε) :
    (N.transport e).Concentrated Δ ε := by
  intro s m hm hex
  have h : ∑ k ∈ univ.filter (fun k => s k ≤ m - Δ), (N.transport e).row s k =
      ∑ j ∈ univ.filter (fun j => (s ∘ e.symm) j ≤ m - Δ), N.row (s ∘ e.symm) j := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp e (fun j => if (s ∘ e.symm) j ≤ m - Δ then N.row (s ∘ e.symm) j else 0)]
    simp [transport]
  rw [h]
  obtain ⟨k, hk⟩ := hex
  exact hc (s ∘ e.symm) m (fun j => hm _) ⟨e k, by simp [hk]⟩

/-- Group sizes `1, 2, 4, …`. -/
def dyadic (n : ℕ) (i : Fin (n + 1)) (c : Bool) : ℕ := 2 ^ (2 * (i : ℕ) + if c then 1 else 0)

theorem dyadic_sum (n : ℕ) : ∑ i : Fin n, (2 ^ (2 * (i : ℕ) + 1) + 2 ^ (2 * (i : ℕ))) + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have h1 : (2 : ℕ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    have h2 : (2 : ℕ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, h1, mul_comm]
    rw [h1, h2, pow_succ]
    omega

theorem dyadic_card (n : ℕ) (E : Type*) [Fintype E] :
    Fintype.card (Ladder n (dyadic n) E) + 1 = 4 ^ (n + 1) + Fintype.card E := by
  have h := dyadic_sum (n + 1)
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_prod_type]
  simp only [Fintype.card_fin, Fintype.sum_bool, dyadic, if_true, Bool.false_eq_true, if_false, add_zero]
  omega

theorem dyadic_step1 (n : ℕ) (i : Fin (n + 1)) : (2 : ℝ) * dyadic n i false ≤ dyadic n i true := by
  simp only [dyadic, if_true, Bool.false_eq_true, if_false, add_zero]
  push_cast
  rw [pow_succ]
  linarith

theorem dyadic_step2 (n : ℕ) (i : Fin n) :
    (2 : ℝ) * dyadic n i.castSucc true ≤ dyadic n i.succ false := by
  simp only [dyadic, if_true, Bool.false_eq_true, if_false, add_zero, Fin.coe_castSucc, Fin.val_succ]
  push_cast
  have : 2 * ((i : ℕ) + 1) = 2 * (i : ℕ) + 1 + 1 := by ring
  rw [this, pow_succ (2 : ℝ) (2 * (i : ℕ) + 1)]
  linarith

theorem dyadic_pos (n : ℕ) (i : Fin (n + 1)) (c : Bool) : 1 ≤ dyadic n i c := Nat.one_le_two_pow

/-- At least `4 ^ (n + 1) - 1` candidates: two score rows at distance `Δ / (2 (n + 1))` whose weights
differ by at least `(2 / 3) (1 - 4 ε)`. -/
theorem dyadic_pair (N : Normalizer J) (n : ℕ) (hJ : 4 ^ (n + 1) ≤ Fintype.card J + 1) {Δ ε : ℝ}
    (hc : N.Concentrated Δ ε) (hΔ : 0 < Δ) :
    ∃ s s' : J → ℝ, (∀ j, |s j - s' j| ≤ Δ / (2 * ((n : ℝ) + 1))) ∧
      2 / 3 * (1 - 4 * ε) ≤ ∑ j, |N.row s j - N.row s' j| := by
  have hcard := dyadic_card n (Fin (Fintype.card J + 1 - 4 ^ (n + 1)))
  rw [Fintype.card_fin] at hcard
  have e : Ladder n (dyadic n) (Fin (Fintype.card J + 1 - 4 ^ (n + 1))) ≃ J :=
    Fintype.equivOfCardEq (by omega)
  obtain ⟨s, s', hd, hs⟩ := ladder_pair (N.transport e) (N.transport_concentrated e hc) hΔ
    (by norm_num : (1 : ℝ) < 2) (dyadic_step1 n) (dyadic_step2 n) (dyadic_pos n)
  refine ⟨s ∘ e.symm, s' ∘ e.symm, fun j => hd _, ?_⟩
  have h : ∑ k, |(N.transport e).row s k - (N.transport e).row s' k| =
      ∑ j, |N.row (s ∘ e.symm) j - N.row (s' ∘ e.symm) j| :=
    Equiv.sum_comp e (fun j => |N.row (s ∘ e.symm) j - N.row (s' ∘ e.symm) j|)
  rw [h] at hs
  refine le_trans (le_of_eq ?_) hs
  ring

/-- Exactly `4 ^ (n + 1) - 1` candidates. -/
theorem dyadic_pair_tight (N : Normalizer J) (n : ℕ) (hJ : Fintype.card J + 1 = 4 ^ (n + 1)) {Δ ε : ℝ}
    (hc : N.Concentrated Δ ε) (hΔ : 0 < Δ) :
    ∃ s s' : J → ℝ, (∀ j, |s j - s' j| ≤ Δ / (2 * ((n : ℝ) + 1))) ∧
      2 / 3 * (1 - 2 * ε) ≤ ∑ j, |N.row s j - N.row s' j| := by
  have hcard := dyadic_card n (Fin 0)
  rw [Fintype.card_fin] at hcard
  have e : Ladder n (dyadic n) (Fin 0) ≃ J := Fintype.equivOfCardEq (by omega)
  obtain ⟨s, s', hd, hs⟩ := ladder_pair_tight (N.transport e) (N.transport_concentrated e hc) hΔ
    (by norm_num : (1 : ℝ) < 2) (dyadic_step1 n) (dyadic_step2 n) (dyadic_pos n)
  refine ⟨s ∘ e.symm, s' ∘ e.symm, fun j => hd _, ?_⟩
  have h : ∑ k, |(N.transport e).row s k - (N.transport e).row s' k| =
      ∑ j, |N.row (s ∘ e.symm) j - N.row (s' ∘ e.symm) j| :=
    Equiv.sum_comp e (fun j => |N.row (s ∘ e.symm) j - N.row (s' ∘ e.symm) j|)
  rw [h] at hs
  refine le_trans (le_of_eq ?_) hs
  ring

theorem bound_of_pair (N : Normalizer J) (n : ℕ) {Δ κ c : ℝ} (hκ : N.Sensitive κ)
    (h : ∃ s s' : J → ℝ, (∀ j, |s j - s' j| ≤ Δ / (2 * ((n : ℝ) + 1))) ∧
      2 / 3 * c ≤ ∑ j, |N.row s j - N.row s' j|) :
    4 * ((n : ℝ) + 1) / 3 * c ≤ κ * Δ := by
  obtain ⟨s, s', hd, hs⟩ := h
  have h := hs.trans (hκ s s' _ hd)
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have h' := mul_le_mul_of_nonneg_left h hn.le
  have e : 2 * ((n : ℝ) + 1) * (κ * (Δ / (2 * ((n : ℝ) + 1)))) = κ * Δ := by field_simp
  rw [e] at h'
  linarith

theorem dyadic_bound (N : Normalizer J) (n : ℕ) (hJ : 4 ^ (n + 1) ≤ Fintype.card J + 1) {Δ ε κ : ℝ}
    (hc : N.Concentrated Δ ε) (hκ : N.Sensitive κ) (hΔ : 0 < Δ) :
    4 * ((n : ℝ) + 1) / 3 * (1 - 4 * ε) ≤ κ * Δ :=
  N.bound_of_pair n hκ (N.dyadic_pair n hJ hc hΔ)

theorem dyadic_bound_tight (N : Normalizer J) (n : ℕ) (hJ : Fintype.card J + 1 = 4 ^ (n + 1)) {Δ ε κ : ℝ}
    (hc : N.Concentrated Δ ε) (hκ : N.Sensitive κ) (hΔ : 0 < Δ) :
    4 * ((n : ℝ) + 1) / 3 * (1 - 2 * ε) ≤ κ * Δ :=
  N.bound_of_pair n hκ (N.dyadic_pair_tight n hJ hc hΔ)

/-- Far weights give far aggregates of values `0` and `1`. -/
theorem values_of_pair (N : Normalizer J) (s s' : J → ℝ) :
    ∃ v : J → ℝ, (∀ j, v j = 0 ∨ v j = 1) ∧
      ∑ j, N.row s j * v j - ∑ j, N.row s' j * v j = (∑ j, |N.row s j - N.row s' j|) / 2 := by
  classical
  refine ⟨fun j => if N.row s' j ≤ N.row s j then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : N.row s' j ≤ N.row s j
    · right; simp [h]
    · left; simp [h]
  · have hz : ∑ j, (N.row s j - N.row s' j) = 0 := by
      rw [Finset.sum_sub_distrib, N.total, N.total, sub_self]
    have e : ∀ j, N.row s j * (if N.row s' j ≤ N.row s j then (1 : ℝ) else 0) -
        N.row s' j * (if N.row s' j ≤ N.row s j then (1 : ℝ) else 0) =
        (|N.row s j - N.row s' j| + (N.row s j - N.row s' j)) / 2 := by
      intro j
      by_cases h : N.row s' j ≤ N.row s j
      · rw [if_pos h, abs_of_nonneg (by linarith)]; ring
      · rw [if_neg h, abs_of_neg (by linarith)]; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_div,
      Finset.sum_add_distrib, hz, add_zero]

/-- The lower bound for the output of a head. -/
theorem output_gap (N : Normalizer J) (n : ℕ) (hJ : 4 ^ (n + 1) ≤ Fintype.card J + 1) {Δ ε : ℝ}
    (hc : N.Concentrated Δ ε) (hΔ : 0 < Δ) :
    ∃ s s' v : J → ℝ, (∀ j, |s j - s' j| ≤ Δ / (2 * ((n : ℝ) + 1))) ∧ (∀ j, v j = 0 ∨ v j = 1) ∧
      (1 - 4 * ε) / 3 ≤ ∑ j, N.row s j * v j - ∑ j, N.row s' j * v j := by
  obtain ⟨s, s', hd, hs⟩ := N.dyadic_pair n hJ hc hΔ
  obtain ⟨v, hv, e⟩ := N.values_of_pair s s'
  refine ⟨s, s', v, hd, hv, ?_⟩
  rw [e]
  linarith

end Dyadic

/-! ### Softmax and hard selection -/

section Examples
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def softNormalizer (β : ℝ) : Normalizer J where
  row s j := soft univ (fun k => β * s k) j
  nonneg _ j := (soft_pos univ univ_nonempty _ j (mem_univ j)).le
  total _ := (soft_prob univ univ_nonempty _).2

theorem soft_symmetric (β : ℝ) : (softNormalizer (J := J) β).Symmetric := by
  intro π s j
  show soft univ (fun k => β * s (π k)) j = soft univ (fun k => β * s k) (π j)
  unfold soft A04.weight mass
  rw [Equiv.sum_comp π (fun k => Real.exp (β * s k))]

theorem soft_sensitive (β : ℝ) (hβ : 0 ≤ β) : (softNormalizer (J := J) β).Sensitive β := by
  intro s s' d hd
  have H := soft_l1_tanh univ univ_nonempty (fun k => β * s' k) (fun k => β * (s k - s' k))
  have e : (fun k => β * s' k + β * (s k - s' k)) = fun k => β * s k := by funext k; ring
  rw [e] at H
  set o := LTIntRelease.LTabs.A03.oscillation (univ : Finset J) univ_nonempty (fun k => β * (s k - s' k))
  have ho : 0 ≤ o := oscillation_nonneg' _ _ _
  have hub : o ≤ 2 * (β * d) := by
    have h1 : ∀ k ∈ (univ : Finset J), β * (s k - s' k) ≤ β * d := fun k _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd k)) hβ
    have h2 : ∀ k ∈ (univ : Finset J), -(β * d) ≤ β * (s k - s' k) := fun k _ => by
      have := neg_le_of_abs_le (hd k)
      nlinarith
    have h3 := LTIntRelease.LTabs.A03.finiteMax_le univ univ_nonempty (fun k => β * (s k - s' k)) (β * d) h1
    have h4 := LTIntRelease.LTabs.A03.le_finiteMin univ univ_nonempty (fun k => β * (s k - s' k)) (-(β * d)) h2
    show LTIntRelease.LTabs.A03.finiteMax _ _ _ - LTIntRelease.LTabs.A03.finiteMin _ _ _ ≤ _
    linarith
  have ht := tanh_le_self (o / 4) (by linarith)
  calc ∑ j, |soft univ (fun k => β * s k) j - soft univ (fun k => β * s' k) j|
      ≤ 2 * Real.tanh (o / 4) := H
    _ ≤ β * d := by linarith

theorem soft_concentrated (β Δ : ℝ) (hβ : 0 ≤ β) (hΔ : 0 < Δ) :
    (softNormalizer (J := J) β).Concentrated Δ
      (((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) - 1 + Real.exp (β * Δ))) := by
  intro s m hm hex
  obtain ⟨t, ht⟩ := hex
  set L := univ.filter (fun j => s j ≤ m - Δ)
  have hcard1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have htL : t ∉ L := by
    simp only [L, mem_filter, mem_univ, true_and, not_le]
    linarith
  set W := ∑ k, Real.exp (β * s k)
  set A := ∑ j ∈ L, Real.exp (β * s j)
  set a := ((Fintype.card J : ℝ) - 1) * Real.exp (β * (m - Δ))
  set c := Real.exp (β * m)
  have hA : A ≤ a := by
    have h1 : A ≤ ∑ _j ∈ L, Real.exp (β * (m - Δ)) := by
      refine Finset.sum_le_sum (fun j hj => Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (by simpa [L] using hj) hβ
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (L.card : ℝ) ≤ (Fintype.card J : ℝ) - 1 := by
      have h3 : L ⊆ univ.erase t := fun j hj => mem_erase.mpr ⟨fun e => htL (e ▸ hj), mem_univ j⟩
      have h4 := Finset.card_le_card h3
      rw [Finset.card_erase_of_mem (mem_univ t), Finset.card_univ] at h4
      have h5 : ((Fintype.card J - 1 : ℕ) : ℝ) = (Fintype.card J : ℝ) - 1 := by
        rw [Nat.cast_sub Fintype.card_pos]; simp
      rw [← h5]
      exact_mod_cast h4
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hW : A + c ≤ W := by
    have h1 : A + c = ∑ j ∈ insert t L, Real.exp (β * s j) := by
      rw [Finset.sum_insert htL, add_comm, ht]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have hc : 0 < c := Real.exp_pos _
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hWpos : 0 < W := by linarith
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) (Real.exp_pos _).le
  have e1 : ∑ j ∈ L, (softNormalizer (J := J) β).row s j = A / W := by
    show ∑ j ∈ L, Real.exp (β * s j) / W = A / W
    rw [← Finset.sum_div]
  have e2 : ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) - 1 + Real.exp (β * Δ)) = a / (a + c) := by
    have h1 : c = Real.exp (β * (m - Δ)) * Real.exp (β * Δ) := by
      rw [← Real.exp_add]
      show Real.exp (β * m) = _
      congr 1; ring
    have h2 := Real.exp_pos (β * (m - Δ))
    have h3 := Real.exp_pos (β * Δ)
    have h4 : (Fintype.card J : ℝ) - 1 + Real.exp (β * Δ) ≠ 0 := by
      have : 0 ≤ (Fintype.card J : ℝ) - 1 := by linarith
      positivity
    have h5 : a + c = Real.exp (β * (m - Δ)) * ((Fintype.card J : ℝ) - 1 + Real.exp (β * Δ)) := by
      rw [h1]; simp only [a]; ring
    rw [h5]
    simp only [a]
    field_simp
    ring
  rw [e1, e2, div_le_div_iff₀ hWpos (by linarith)]
  nlinarith

/-- The product of sensitivity and separation for softmax. -/
theorem soft_product (n β Δ : ℝ) (hn : 1 < n) :
    Real.log ((n - 1) * (1 - (n - 1) / (n - 1 + Real.exp (β * Δ))) /
      ((n - 1) / (n - 1 + Real.exp (β * Δ)))) = β * Δ := by
  have h1 := Real.exp_pos (β * Δ)
  have h2 : 0 < n - 1 := by linarith
  have h3 : n - 1 + Real.exp (β * Δ) ≠ 0 := by positivity
  have e : (n - 1) * (1 - (n - 1) / (n - 1 + Real.exp (β * Δ))) /
      ((n - 1) / (n - 1 + Real.exp (β * Δ))) = Real.exp (β * Δ) := by
    field_simp
  rw [e, Real.log_exp]

/-- Candidates with the largest score. -/
def winners (s : J → ℝ) : Finset J := univ.filter (fun j => ∀ k, s k ≤ s j)

omit [DecidableEq J] [Nonempty J] in
theorem mem_winners (s : J → ℝ) (j : J) : j ∈ winners s ↔ ∀ k, s k ≤ s j := by simp [winners]

omit [DecidableEq J] in
theorem winners_nonempty (s : J → ℝ) : (winners s).Nonempty := by
  obtain ⟨j, hj⟩ := Finite.exists_max s
  exact ⟨j, (mem_winners s j).mpr hj⟩

/-- Hard selection: uniform weights on the winners. -/
def hardNormalizer : Normalizer J where
  row s j := if j ∈ winners s then 1 / ((winners s).card : ℝ) else 0
  nonneg s j := by
    split
    · positivity
    · exact le_rfl
  total s := by
    have hc : ((winners s).card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr (winners_nonempty s)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

theorem hard_concentrated (Δ : ℝ) (hΔ : 0 < Δ) :
    (hardNormalizer (J := J)).Concentrated Δ 0 := by
  intro s m hm hex
  obtain ⟨t, ht⟩ := hex
  refine le_of_eq (Finset.sum_eq_zero (fun j hj => ?_))
  have hj' : s j ≤ m - Δ := by simpa using hj
  show (if j ∈ winners s then 1 / ((winners s).card : ℝ) else 0) = 0
  rw [if_neg]
  intro hw
  have := (mem_winners s j).mp hw t
  linarith

end Examples

/-! ### Large scale of the scores -/

section Scale
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- For every tolerance there is a gap beyond which the lagging candidates are negligible. -/
def Selective (N : Normalizer J) : Prop := ∀ δ > 0, ∃ Δ > 0, N.Concentrated Δ δ

theorem exists_gap (s : J → ℝ) (M : Finset J) (m : ℝ) (h : ∀ j, j ∉ M → s j < m) :
    ∃ γ > 0, ∀ j, j ∉ M → s j + γ ≤ m := by
  by_cases hne : (univ \ M).Nonempty
  · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_max_image (univ \ M) s hne
    refine ⟨m - s j0, ?_, fun j hj => ?_⟩
    · have := h j0 (by simpa using hj0)
      linarith
    · have := hmin j (by simpa using hj)
      linarith
  · exact ⟨1, one_pos, fun j hj => absurd ⟨j, by simpa using hj⟩ hne⟩

/-- All symmetric selective normalizers have the same limit: hard selection. -/
theorem hard_limit [Nonempty J] (N : Normalizer J) (hN : N.Symmetric) (hs : N.Selective) (s : J → ℝ)
    (j : J) : Tendsto (fun l : ℝ => N.row (fun k => l * s k) j) atTop
      (𝓝 ((hardNormalizer (J := J)).row s j)) := by
  obtain ⟨t, ht⟩ := winners_nonempty s
  have hmax := (mem_winners s t).mp ht
  have hout : ∀ k, k ∉ winners s → s k < s t := by
    intro k hk
    rw [mem_winners] at hk
    push_neg at hk
    obtain ⟨i, hi⟩ := hk
    exact lt_of_lt_of_le hi (hmax i)
  obtain ⟨γ, hγ, hgap⟩ := exists_gap s (winners s) (s t) hout
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨Δ, hΔ, hc⟩ := hs (δ / 2) (by linarith)
  refine ⟨Δ / γ, fun l hl => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hlγ : Δ ≤ l * γ := by
    rw [ge_iff_le, div_le_iff₀ hγ] at hl
    exact hl
  have hsub : ∑ k ∈ univ \ winners s, N.row (fun k => l * s k) k ≤ δ / 2 := by
    refine le_trans ?_ (hc (fun k => l * s k) (l * s t)
      (fun k => mul_le_mul_of_nonneg_left (hmax k) hl0.le) ⟨t, rfl⟩)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => N.nonneg _ _)
    simp only [mem_filter, mem_univ, true_and]
    have := mul_le_mul_of_nonneg_left (hgap k (by simpa using hk)) hl0.le
    nlinarith
  have hwin : ∀ k ∈ winners s, N.row (fun k => l * s k) k = N.row (fun k => l * s k) t := by
    intro k hk
    refine N.equal_scores hN _ ?_
    have h1 := (mem_winners s k).mp hk t
    have h2 := hmax k
    show l * s k = l * s t
    rw [le_antisymm h2 h1]
  have htot := N.total (fun k => l * s k)
  rw [← Finset.sum_sdiff (subset_univ (winners s)), Finset.sum_congr rfl hwin, Finset.sum_const,
    nsmul_eq_mul] at htot
  set w := N.row (fun k => l * s k) t
  set R := ∑ k ∈ univ \ winners s, N.row (fun k => l * s k) k
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => N.nonneg _ _)
  have hcard : (1 : ℝ) ≤ (winners s).card := by exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
  rw [Real.dist_eq]
  show |N.row (fun k => l * s k) j - (if j ∈ winners s then 1 / ((winners s).card : ℝ) else 0)| < δ
  by_cases hj : j ∈ winners s
  · rw [if_pos hj, hwin j hj]
    have e : w - 1 / ((winners s).card : ℝ) = -(R / (winners s).card) := by
      have hne : ((winners s).card : ℝ) ≠ 0 := by linarith
      field_simp
      linarith
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    have : R / (winners s).card ≤ R := div_le_self hR hcard
    linarith
  · rw [if_neg hj, sub_zero, abs_of_nonneg (N.nonneg _ _)]
    have : N.row (fun k => l * s k) j ≤ R :=
      Finset.single_le_sum (f := fun k => N.row (fun k => l * s k) k) (fun k _ => N.nonneg _ _)
        (by simpa using hj)
    linarith

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A head with scores scaled by `l → ∞` converges to the value of the strict winner, jointly with
converging states. -/
theorem attention_tendsto (N : Normalizer J) (hs : N.Selective) (x : ℝ → X) (x0 : X)
    (hx : Tendsto x atTop (𝓝 x0)) (s : X → J → ℝ) (v : X → J → V)
    (hsc : ∀ j, ContinuousAt (fun y => s y j) x0) (hvc : ∀ j, ContinuousAt (fun y => v y j) x0)
    (t : J) (ht : ∀ j, j ≠ t → s x0 j < s x0 t) :
    Tendsto (fun l : ℝ => ∑ j, N.row (fun k => l * s (x l) k) j • v (x l) j) atTop (𝓝 (v x0 t)) := by
  obtain ⟨γ, hγ, hgap⟩ := exists_gap (s x0) {t} (s x0 t) (fun j hj => ht j (by simpa using hj))
  have hsx : ∀ j, Tendsto (fun l => s (x l) j) atTop (𝓝 (s x0 j)) := fun j => (hsc j).tendsto.comp hx
  have hvx : ∀ j, Tendsto (fun l => v (x l) j) atTop (𝓝 (v x0 j)) := fun j => (hvc j).tendsto.comp hx
  set D := (∑ j, ‖v x0 j - v x0 t‖) + 1 with hDdef
  have hD : 0 < D := by
    have : 0 ≤ ∑ j, ‖v x0 j - v x0 t‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  have hm : ∀ᶠ l in atTop, ∀ j, j ≠ t → s (x l) j + γ / 2 ≤ s (x l) t := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = t
    · exact Filter.Eventually.of_forall (fun l h => absurd hj h)
    · have hlim : Tendsto (fun l => s (x l) t - s (x l) j) atTop (𝓝 (s x0 t - s x0 j)) :=
        (hsx t).sub (hsx j)
      have hlt : γ / 2 < s x0 t - s x0 j := by
        have := hgap j (by simpa using hj)
        linarith
      filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with l hl _
      linarith
  have hd : ∀ᶠ l in atTop, ∀ j, ‖v (x l) j - v (x l) t‖ ≤ D := by
    rw [Filter.eventually_all]
    intro j
    have hlim : Tendsto (fun l => ‖v (x l) j - v (x l) t‖) atTop (𝓝 ‖v x0 j - v x0 t‖) :=
      ((hvx j).sub (hvx t)).norm
    have hlt : ‖v x0 j - v x0 t‖ < D := by
      have := Finset.single_le_sum (f := fun j => ‖v x0 j - v x0 t‖) (fun k _ => norm_nonneg _)
        (mem_univ j)
      simp only [hDdef]
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with l hl
    exact hl.le
  have hdiff : Tendsto (fun l : ℝ => ∑ j, N.row (fun k => l * s (x l) k) j • v (x l) j - v (x l) t) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨Δ, hΔ, hc⟩ := hs (δ / (2 * D)) (by positivity)
    filter_upwards [hm, hd, Filter.eventually_ge_atTop (2 * Δ / γ)] with l h1 h2 h3
    have hl0 : 0 < l := lt_of_lt_of_le (by positivity) h3
    have hlγ : Δ ≤ l * (γ / 2) := by
      rw [div_le_iff₀ hγ] at h3
      linarith
    rw [dist_zero_right]
    have hb := N.leader_aggregate hΔ hc (fun k => l * s (x l) k) t (fun j hj => by
      have := mul_le_mul_of_nonneg_left (h1 j hj) hl0.le
      show l * s (x l) j + Δ ≤ l * s (x l) t
      nlinarith) (v (x l)) h2 hD.le
    have e : δ / (2 * D) * D = δ / 2 := by
      field_simp
      ring
    rw [e] at hb
    linarith
  have := hdiff.add (hvx t)
  simpa using this

/-- One layer with finitely many heads. -/
theorem layer_tendsto {Y H : Type*} [TopologicalSpace Y] {J : H → Type*} [∀ h, Fintype (J h)]
    [∀ h, DecidableEq (J h)] {V : H → Type*} [∀ h, NormedAddCommGroup (V h)] [∀ h, NormedSpace ℝ (V h)]
    (N : ∀ h, Normalizer (J h)) (hN : ∀ h, (N h).Selective) (s : ∀ h, X → J h → ℝ)
    (v : ∀ h, X → J h → V h) (G : X → (∀ h, V h) → Y) (x0 : X) (t : ∀ h, J h)
    (hsc : ∀ h j, ContinuousAt (fun y => s h y j) x0) (hvc : ∀ h j, ContinuousAt (fun y => v h y j) x0)
    (ht : ∀ h j, j ≠ t h → s h x0 j < s h x0 (t h))
    (hG : ContinuousAt (fun p : X × (∀ h, V h) => G p.1 p.2) (x0, fun h => v h x0 (t h)))
    (x : ℝ → X) (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun c : ℝ => G (x c) (fun h => ∑ j, (N h).row (fun k => c * s h (x c) k) j • v h (x c) j)) atTop
      (𝓝 (G x0 (fun h => v h x0 (t h)))) := by
  have hz : Tendsto (fun c : ℝ => fun h => ∑ j, (N h).row (fun k => c * s h (x c) k) j • v h (x c) j) atTop
      (𝓝 (fun h => v h x0 (t h))) :=
    tendsto_pi_nhds.mpr (fun h => attention_tendsto (N h) (hN h) x x0 hx (s h) (v h) (hsc h) (hvc h) (t h) (ht h))
  exact hG.tendsto.comp (hx.prodMk_nhds hz)

/-- States of the scaled computation. -/
def runScaled (F : ℕ → ℝ → X → X) (x0 : X) (c : ℝ) : ℕ → X
  | 0 => x0
  | l + 1 => F l c (runScaled F x0 c l)

theorem stack_tendsto (F : ℕ → ℝ → X → X) (ref : ℕ → X) (L : ℕ)
    (h : ∀ l, l < L → ∀ y : ℝ → X, Tendsto y atTop (𝓝 (ref l)) →
      Tendsto (fun c => F l c (y c)) atTop (𝓝 (ref (l + 1)))) :
    ∀ l, l ≤ L → Tendsto (fun c => runScaled F (ref 0) c l) atTop (𝓝 (ref l)) := by
  intro l
  induction l with
  | zero => intro _; exact tendsto_const_nhds
  | succ l ih => intro hl; exact h l (by omega) _ (ih (by omega))

/-- Replacement of the normalizer: the strict decisions of a computation with hard selection on finitely
many prefixes are reproduced by every selective normalizer at all large scales of the scores. -/
theorem replacement {P A H : Type*} [Finite P] [Finite A] {J : H → Type*} [∀ h, Fintype (J h)]
    [∀ h, DecidableEq (J h)] {V : H → Type*} [∀ h, NormedAddCommGroup (V h)] [∀ h, NormedSpace ℝ (V h)]
    (N : ∀ h, Normalizer (J h)) (hN : ∀ h, (N h).Selective) (L : ℕ) (s : ℕ → ∀ h, X → J h → ℝ)
    (v : ℕ → ∀ h, X → J h → V h) (G : ℕ → X → (∀ h, V h) → X) (ref : P → ℕ → X)
    (t : P → ℕ → ∀ h, J h)
    (href : ∀ p l, l < L → ref p (l + 1) = G l (ref p l) (fun h => v l h (ref p l) (t p l h)))
    (hsc : ∀ p l, l < L → ∀ h j, ContinuousAt (fun y => s l h y j) (ref p l))
    (hvc : ∀ p l, l < L → ∀ h j, ContinuousAt (fun y => v l h y j) (ref p l))
    (hwin : ∀ p l, l < L → ∀ h j, j ≠ t p l h → s l h (ref p l) j < s l h (ref p l) (t p l h))
    (hG : ∀ p l, l < L → ContinuousAt (fun q : X × (∀ h, V h) => G l q.1 q.2)
      (ref p l, fun h => v l h (ref p l) (t p l h)))
    (pref : X → A → ℝ) (hpref : ∀ p a, ContinuousAt (fun y => pref y a) (ref p L)) (win : P → A)
    (hw : ∀ p a, a ≠ win p → pref (ref p L) a < pref (ref p L) (win p)) :
    ∀ᶠ c in atTop, ∀ p a, a ≠ win p →
      pref (runScaled (fun l c x => G l x (fun h => ∑ j, (N h).row (fun k => c * s l h x k) j • v l h x j))
        (ref p 0) c L) a <
      pref (runScaled (fun l c x => G l x (fun h => ∑ j, (N h).row (fun k => c * s l h x k) j • v l h x j))
        (ref p 0) c L) (win p) := by
  rw [Filter.eventually_all]
  intro p
  rw [Filter.eventually_all]
  intro a
  by_cases ha : a = win p
  · exact Filter.Eventually.of_forall (fun c h => absurd ha h)
  · have hst := stack_tendsto
      (fun l c x => G l x (fun h => ∑ j, (N h).row (fun k => c * s l h x k) j • v l h x j)) (ref p) L
      (fun l hl y hy => by
        rw [href p l hl]
        exact layer_tendsto N hN (s l) (v l) (G l) (ref p l) (t p l) (hsc p l hl) (hvc p l hl)
          (hwin p l hl) (hG p l hl) y hy) L le_rfl
    have hlim := ((hpref p (win p)).tendsto.comp hst).sub ((hpref p a).tendsto.comp hst)
    have hpos : 0 < pref (ref p L) (win p) - pref (ref p L) a := by linarith [hw p a ha]
    filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with c hc _
    simp only [Function.comp_apply] at hc
    linarith

/-! ### The minimal condition -/

def ShiftInvariant (N : Normalizer J) : Prop := ∀ (s : J → ℝ) (c : ℝ), N.row (fun k => s k + c) = N.row s

/-- Raising the competitors does not raise the weight of the leader. -/
def LeaderMonotone (N : Normalizer J) : Prop :=
  ∀ (s s' : J → ℝ) (t : J), s t = s' t → (∀ j, s j ≤ s' j) → N.row s' t ≤ N.row s t

theorem leader_tfae (N : Normalizer J) (hsh : N.ShiftInvariant) (hm : N.LeaderMonotone) :
    List.TFAE [
      ∀ t, Tendsto (fun d : ℝ => N.row (fun k => if k = t then d else 0) t) atTop (𝓝 1),
      ∀ δ > 0, ∃ d > 0, ∀ (s : J → ℝ) (t : J), (∀ j, j ≠ t → s j + d ≤ s t) → 1 - δ ≤ N.row s t,
      ∀ (s : J → ℝ) (t : J), (∀ j, j ≠ t → s j < s t) →
        Tendsto (fun l : ℝ => N.row (fun k => l * s k) t) atTop (𝓝 1)] := by
  tfae_have 1 → 2 := by
    intro h δ hδ
    have hall : ∀ᶠ d in atTop, ∀ t, 1 - δ ≤ N.row (fun k => if k = t then d else 0) t := by
      rw [Filter.eventually_all]
      intro t
      filter_upwards [(h t).eventually (lt_mem_nhds (by linarith : 1 - δ < 1))] with d hd
      exact hd.le
    obtain ⟨d, hd, hd0⟩ := (hall.and (Filter.eventually_gt_atTop 0)).exists
    refine ⟨d, hd0, fun s t hs => ?_⟩
    have h1 := hm s (fun k => if k = t then s t else s t - d) t (by simp) (fun j => by
      by_cases hj : j = t
      · simp [hj]
      · simp only [hj, if_false]
        linarith [hs j hj])
    have h2 : (fun k => if k = t then s t else s t - d) =
        fun k => (if k = t then d else 0) + (s t - d) := by
      funext k
      by_cases hk : k = t
      · simp [hk]
      · simp [hk]
    rw [h2, hsh (fun k => if k = t then d else 0) (s t - d)] at h1
    exact (hd t).trans h1
  tfae_have 2 → 3 := by
    intro h s t hs
    obtain ⟨γ, hγ, hgap⟩ := exists_gap s {t} (s t) (fun j hj => hs j (by simpa using hj))
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨d, hd, hb⟩ := h (δ / 2) (by linarith)
    refine ⟨d / γ, fun l hl => ?_⟩
    have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
    have hlγ : d ≤ l * γ := by
      rw [ge_iff_le, div_le_iff₀ hγ] at hl
      exact hl
    have h1 := hb (fun k => l * s k) t (fun j hj => by
      have := mul_le_mul_of_nonneg_left (hgap j (by simpa using hj)) hl0.le
      show l * s j + d ≤ l * s t
      nlinarith)
    have h2 := N.row_le_one (fun k => l * s k) t
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  tfae_have 3 → 1 := by
    intro h t
    have h1 := h (fun k => if k = t then 1 else 0) t (fun j hj => by simp [hj])
    have h2 : (fun l : ℝ => N.row (fun k => l * (if k = t then (1 : ℝ) else 0)) t) =
        fun d : ℝ => N.row (fun k => if k = t then d else 0) t := by
      funext l
      congr 1
      funext k
      by_cases hk : k = t
      · simp [hk]
      · simp [hk]
    rw [h2] at h1
    exact h1
  tfae_finish

end Scale

end Normalizer
end
end LTIntRelease.LTabs.A04
