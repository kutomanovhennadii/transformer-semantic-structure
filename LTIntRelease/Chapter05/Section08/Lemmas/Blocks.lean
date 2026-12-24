/- Helper lemmas of Theorem 534: one transformer block that averages one coordinate of the messages over the
prefix and writes given vectors at finitely many states. -/
import LTIntRelease.Chapter05.Section08.Lemmas.Network
import LTIntRelease.Chapter06.Core.LegacySemanticPhysicalInterpolation

namespace LTIntRelease.LTInt.Ch5
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
open LTIntRelease.Literature.ModernCausal LTIntRelease.Literature.ModernCausal.LocalMaps
noncomputable section

/-- RMSNorm with unit gains. -/
theorem rms_one_apply {D : ℕ} (ε : ℝ) (z : Fin D → ℝ) (i : Fin D) :
    rmsNorm ε 1 0 z i = z i / Real.sqrt ((∑ j, z j ^ 2) / D + ε) := by
  simp [rmsNorm, normMap]

/-- With zero queries the head writes the uniform mean of the values. -/
theorem attention_zero {d w n : ℕ} (p : BlockSlot d w → ℝ) (hq : queryKey p false = 0)
    (h : Fin (d + 1) → ℝ) (M : Fin n → Fin (d + 1) → ℝ) (δ : Fin n → ℤ) :
    attentionMap p h ((univ : Finset (Fin n)).val.map fun j => (M j, δ j)) =
      fun i => ∑ c, outMatrix p i c * ((n : ℝ)⁻¹ * ∑ j, attnValue p (M j) c) := by
  have hQ : attnQuery p h = 0 := by
    funext a
    simp [attnQuery, hq]
  have hw : ∀ y, attnWeight p h y = 1 := by
    intro y
    simp [attnWeight, hQ, ropeScore]
  have hs : (((univ : Finset (Fin n)).val.map fun j => (M j, δ j)).map (attnWeight p h)).sum = n := by
    rw [Multiset.map_map]
    show ∑ j : Fin n, attnWeight p h (M j, δ j) = n
    simp [hw]
  funext i
  unfold attentionMap attnAggregate
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hs, Multiset.map_map]
  congr 1
  show ∑ j : Fin n, attnWeight p h (M j, δ j) / (n : ℝ) * attnValue p (M j) c = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw, one_div]

/-- The parameters of a block with unit gains and zero queries and keys. -/
def mkBlock {d N : ℕ} (Vm : Fin d → Fin (d + 1) → ℝ) (Om : Fin (d + 1) → Fin d → ℝ)
    (g u : Fin N → Fin (d + 1) → ℝ) (dn : Fin (d + 1) → Fin N → ℝ) : BlockSlot d N → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl q)) => Vm q.1 q.2
  | .inr (.inr (.inr (.inl q))) => Om q.1 q.2
  | .inr (.inr (.inr (.inr (.inl q)))) => if q.1 then u q.2.1 q.2.2 else g q.2.1 q.2.2
  | .inr (.inr (.inr (.inr (.inr q)))) => dn q.1 q.2

/-- Exact interpolation at finitely many distinct states by one normalized SwiGLU part. -/
theorem ff_fit {d : ℕ} {K : Type} [Fintype K] (φ : K → Fin (d + 1) → ℝ) (hinj : Function.Injective φ)
    (i₀ : Fin (d + 1)) (h0 : ∀ k, φ k i₀ = 1) (y : K → Fin (d + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g u : Fin (Fintype.card K) → Fin (d + 1) → ℝ) (dn : Fin (d + 1) → Fin (Fintype.card K) → ℝ),
      ∀ k c, ∑ a, dn c a * (siluFun (∑ j, g a j * rmsNorm ε 1 0 (φ k) j) *
        ∑ j, u a j * rmsNorm ε 1 0 (φ k) j) = y k c := by
  classical
  let e := Fintype.equivFin K
  obtain ⟨k, w, a, W, _, h, _⟩ := P05.semantic_physical_finite_interpolation i₀
    (fun i => φ (e.symm i)) (hinj.comp e.symm.injective) (fun i => h0 _) ε hε ∅ (fun i => y (e.symm i))
    (fun _ _ hc => absurd hc (Finset.not_mem_empty _))
  refine ⟨fun a' c => k * (w c - if c = i₀ then a a' else 0), fun _ c => if c = i₀ then 1 else 0,
    fun c j => W c j / k, fun q c => ?_⟩
  have h1 := h (e q) c
  have hn : evalMap (rms (fun _ => 1) ε hε) (φ (e.symm (e q))) = rmsNorm ε 1 0 (φ q) := by
    funext i
    rw [rms_eval, rms_one_apply, e.symm_apply_apply, one_mul, Fintype.card_fin]
  rw [hn] at h1
  simp only [e.symm_apply_apply] at h1
  rw [P05.semanticPhysicalFF, swiglu_eval, P05.semanticPhysicalDown, affine_eval, zero_add] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : (P05.semanticPhysicalGate i₀ w a k j).eval (rmsNorm ε 1 0 (φ q)) =
      ∑ c, k * (w c - if c = i₀ then a j else 0) * rmsNorm ε 1 0 (φ q) c :=
    (affine_eval (fun j c => k * (w c - (if c = i₀ then a j else 0))) (fun _ => 0) _ j).trans (zero_add _)
  have hu : (P05.semanticPhysicalUp (N := Fintype.card K) i₀ j).eval (rmsNorm ε 1 0 (φ q)) =
      ∑ c, (if c = i₀ then 1 else 0) * rmsNorm ε 1 0 (φ q) c :=
    (affine_eval (fun (_ : Fin (Fintype.card K)) c => if c = i₀ then (1 : ℝ) else 0)
      (fun _ => 0) _ j).trans (zero_add _)
  rw [hg, hu]
  rfl

/-- The block whose fully connected part writes nothing: its last matrix is zero. -/
def noDown {d w : ℕ} (p : BlockSlot d w → ℝ) : BlockSlot d w → ℝ
  | .inl q => p (.inl q)
  | .inr (.inl q) => p (.inr (.inl q))
  | .inr (.inr (.inl q)) => p (.inr (.inr (.inl q)))
  | .inr (.inr (.inr (.inl q))) => p (.inr (.inr (.inr (.inl q))))
  | .inr (.inr (.inr (.inr (.inl q)))) => p (.inr (.inr (.inr (.inr (.inl q)))))
  | .inr (.inr (.inr (.inr (.inr _)))) => 0

/-- One block: the head writes into the coordinate `dst` the mean of the coordinate `src` of the messages, and
the fully connected part adds the vector `y k` at the state `φ k`; without its last matrix only the head
writes. -/
theorem block_fit_full {d : ℕ} (hd : 0 < d) {K : Type} [Fintype K] (φ : K → Fin (d + 1) → ℝ)
    (hinj : Function.Injective φ) (i₀ src dst : Fin (d + 1)) (h0 : ∀ k, φ k i₀ = 1)
    (y : K → Fin (d + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : BlockSlot d (Fintype.card K) → ℝ, queryKey p false = 0 ∧
      (∀ x, (blockLayer ε p).message x = rmsNorm ε 1 0 x) ∧
      (∀ x n (M : Fin n → Fin (d + 1) → ℝ) k,
        φ k = x + Pi.single dst ((n : ℝ)⁻¹ * ∑ j, M j src) → (blockLayer ε p).step x n M = φ k + y k) ∧
      ∀ x n (M : Fin n → Fin (d + 1) → ℝ),
        (blockLayer ε (noDown p)).step x n M = x + Pi.single dst ((n : ℝ)⁻¹ * ∑ j, M j src) := by
  obtain ⟨g, u, dn, hfit⟩ := ff_fit φ hinj i₀ h0 y hε
  obtain ⟨p, hp⟩ : ∃ p, p = mkBlock (fun c j => if c = ⟨0, hd⟩ ∧ j = src then 1 else 0)
    (fun j c => if c = ⟨0, hd⟩ ∧ j = dst then 1 else 0) g u dn := ⟨_, rfl⟩
  have hq : queryKey p false = 0 := by rw [hp]; rfl
  have hg : ∀ b, normGain p b = 1 := fun b => by rw [hp]; rfl
  have ha : ∀ x n (M : Fin n → Fin (d + 1) → ℝ), attentionMap p (rmsNorm ε (normGain p false) 0 x)
      ((univ : Finset (Fin n)).val.map fun j => (M j, ((j : ℕ) : ℤ) - ((n : ℤ) - 1))) =
      Pi.single dst ((n : ℝ)⁻¹ * ∑ j, M j src) := by
    intro x n M
    have hv : ∀ j, attnValue p (M j) ⟨0, hd⟩ = M j src := by
      intro j
      show ∑ i, valueMatrix p ⟨0, hd⟩ i * M j i = _
      have : ∀ i, valueMatrix p ⟨0, hd⟩ i = if i = src then 1 else 0 := fun i => by
        rw [hp]
        show (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ ∧ i = src then (1 : ℝ) else 0) = _
        simp
      simp [this]
    rw [attention_zero p hq]
    funext i
    have : ∀ c, outMatrix p i c = if c = ⟨0, hd⟩ then (if i = dst then 1 else 0) else 0 := fun c => by
      rw [hp]
      show (if c = (⟨0, hd⟩ : Fin d) ∧ i = dst then (1 : ℝ) else 0) = _
      rw [ite_and]
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul, hv]
    rw [Pi.single_apply]
  refine ⟨p, hq, fun x => ?_, fun x n M k hk => ?_, fun x n M => ?_⟩
  · show rmsNorm ε (normGain p false) 0 x = _
    rw [hg]
  · show x + attentionMap p _ _ + swigluMap p (rmsNorm ε (normGain p true) 0 (x + attentionMap p _ _)) = _
    rw [ha, ← hk, hg]
    congr 1
    funext c
    refine Eq.trans ?_ (hfit k c)
    unfold swigluMap
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hp]
    rfl
  · have hs : ∀ z, swigluMap (noDown p) z = 0 := fun z => funext fun c =>
      Finset.sum_eq_zero fun a _ => zero_mul _
    show x + attentionMap p (rmsNorm ε (normGain p false) 0 x) _ + swigluMap (noDown p) _ = _
    rw [hs, add_zero, ha]

/-- The same block without the last statement. -/
theorem block_fit {d : ℕ} (hd : 0 < d) {K : Type} [Fintype K] (φ : K → Fin (d + 1) → ℝ)
    (hinj : Function.Injective φ) (i₀ src dst : Fin (d + 1)) (h0 : ∀ k, φ k i₀ = 1)
    (y : K → Fin (d + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : BlockSlot d (Fintype.card K) → ℝ, queryKey p false = 0 ∧
      (∀ x, (blockLayer ε p).message x = rmsNorm ε 1 0 x) ∧
      ∀ x n (M : Fin n → Fin (d + 1) → ℝ) k,
        φ k = x + Pi.single dst ((n : ℝ)⁻¹ * ∑ j, M j src) → (blockLayer ε p).step x n M = φ k + y k := by
  obtain ⟨p, h1, h2, h3, -⟩ := block_fit_full hd φ hinj i₀ src dst h0 y hε
  exact ⟨p, h1, h2, h3⟩

/-- The block with zero matrices does not change the state. -/
theorem idle_step {d : ℕ} (ε : ℝ) (x : Fin (d + 1) → ℝ) (n : ℕ) (M : Fin n → Fin (d + 1) → ℝ) :
    (blockLayer ε (mkBlock (d := d) (N := 0) 0 0 0 0 0)).step x n M = x := by
  obtain ⟨p, hp⟩ : ∃ p, p = mkBlock (d := d) (N := 0) 0 0 0 0 0 := ⟨_, rfl⟩
  have ho : outMatrix p = 0 := by rw [hp]; rfl
  have ha : ∀ h S, attentionMap p h S = 0 := fun h S => by
    funext i
    simp [attentionMap, ho]
  have hs : ∀ z, swigluMap p z = 0 := fun z => by
    funext i
    simp [swigluMap]
  rw [← hp]
  show x + attentionMap p _ _ + swigluMap p _ = x
  rw [ha, hs, add_zero, add_zero]

/-- A new coordinate can be written so that after the normalization it has any given value of modulus at
most `1/2`. -/
theorem exists_write {D : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Fin D → ℝ) (i : Fin D) (hz : z i = 0) {v : ℝ}
    (hv : |v| ≤ 1 / 2) : ∃ c, rmsNorm ε 1 0 (z + Pi.single i c) i = v := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast (Fin.pos i)
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at this
    norm_num at this ⊢
    exact this
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, z j ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha : 0 < S / D + ε := by positivity
  have ht : 0 < 1 - v ^ 2 / D := by
    have : v ^ 2 / D ≤ v ^ 2 := div_le_self (sq_nonneg _) hD
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = (S / D + ε) / (1 - v ^ 2 / D) := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ div_pos ha ht
  have hsum : ∀ c, ∑ j, (z + Pi.single i c : Fin D → ℝ) j ^ 2 = S + c ^ 2 := by
    intro c
    have h1 : ∀ j, (z + Pi.single i c : Fin D → ℝ) j ^ 2 = z j ^ 2 + if j = i then c ^ 2 else 0 := by
      intro j
      rw [Pi.add_apply, Pi.single_apply]
      by_cases h : j = i
      · rw [if_pos h, if_pos h, h, hz]
        ring
      · rw [if_neg h, if_neg h, add_zero, add_zero]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
      if_pos (Finset.mem_univ _), hS]
  refine ⟨v * Real.sqrt R, ?_⟩
  rw [rms_one_apply, hsum, Pi.add_apply, hz, Pi.single_eq_same, zero_add]
  have h2 : (S + (v * Real.sqrt R) ^ 2) / D + ε = R := by
    rw [mul_pow, Real.sq_sqrt hR0.le]
    have h3 : R * (1 - v ^ 2 / D) = S / D + ε := by rw [hR]; exact div_mul_cancel₀ _ ht.ne'
    have h4 : (S + v ^ 2 * R) / D = S / D + R * (v ^ 2 / D) := by ring
    rw [h4]
    linarith
  rw [h2]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hR0).ne'

end
end LTIntRelease.LTInt.Ch5
