/- Helper lemmas for items 6, 7 and 8 of Theorem 379: the order of a table along a graph of
declared contracts. The order laws of the contracts are those of Theorem 366 (Section 4.3). -/
import LTIntRelease.Chapter04.Section04.Definitions
import LTIntRelease.Chapter04.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section

namespace Contracts

variable {n N : ℕ}

/-! ### The order law of every contract -/

theorem charSupport_tuple {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] (T : ∀ i, SignGroup N → M i) :
    charSupport (fun g i => T i g) ⊆ ⋃ i, charSupport (T i) := by
  intro I hI
  by_contra h
  apply hI
  show coefficient _ I = 0
  funext i
  have h1 := coefficient_map (LinearMap.proj i : (∀ i, M i) →ₗ[ℝ] M i) (fun g j => T j g) I
  have h2 : coefficient (T i) I = 0 :=
    coefficient_eq_zero (fun hmem => h (Set.mem_iUnion.2 ⟨i, hmem⟩))
  exact h1.symm.trans h2

theorem tableOrder_mono {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {W : SignGroup N → V} {W' : SignGroup N → V'}
    (h : charSupport W' ⊆ charSupport W) : tableOrder W' ≤ tableOrder W := by
  rw [tableOrder_le_iff]
  intro I hI
  exact card_le_tableOrder W (h hI)

section Local

variable {G : CGraph n} {W : ∀ v, SignGroup N → G.V v}

theorem order_pointwise {v p : Fin n} (Chan : Type) [Fintype Chan]
    [MulAction (SignGroup N) Chan] (eIn : G.V p ≃ₗ[ℝ] (Chan → ℝ))
    (eOut : G.V v ≃ₗ[ℝ] (Chan → ℝ)) (φ : ℝ → ℝ)
    (hW : ∀ g, eIn (W p g) = permRep N Chan g (eIn (W p 1)))
    (horb : ∀ c : Chan, ∃ ro : ℕ, Nat.card (MulAction.orbit (SignGroup N) c) = 2 ^ ro)
    (h : ∀ g, W v g = eOut.symm (fun c => φ (eIn (W p g) c))) (m : ℕ)
    (hm : tableOrder (W p) ≤ m) :
    tableOrder (W v) ≤ max 1 (Finset.univ.sup fun c : Chan =>
      Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c))) * m := by
  let Wh : SignGroup N → (Chan → ℝ) := fun g => eIn (W p g)
  have hWh : tableOrder Wh ≤ m :=
    (tableOrder_mono (charSupport_map eIn.toLinearMap (W p))).trans hm
  let Wh' : SignGroup N → (Chan → ℝ) := fun g c => φ (Wh g c)
  have hv : tableOrder (W v) ≤ tableOrder Wh' := by
    refine tableOrder_mono ?_
    have e : W v = fun g => eOut.symm.toLinearMap (Wh' g) := funext h
    rw [e]
    exact charSupport_map eOut.symm.toLinearMap Wh'
  refine hv.trans ?_
  rw [tableOrder_le_iff]
  intro I hI
  obtain ⟨c, hc⟩ : ∃ c, coefficient Wh' I c ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hI (funext hall)
  obtain ⟨ro, hro⟩ := horb c
  let R : (Chan → ℝ) →ₗ[ℝ] (MulAction.orbit (SignGroup N) c → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Subtype.val : MulAction.orbit (SignGroup N) c → Chan)
  have hWO : ∀ g, R (Wh g) = permRep N (MulAction.orbit (SignGroup N) c) g (R (Wh 1)) := by
    intro g
    funext x
    have := congrFun (hW g) x.1
    simpa [R, Wh, permRep] using this
  have hRm : tableOrder (fun g => R (Wh g)) ≤ m :=
    (tableOrder_mono (charSupport_map R Wh)).trans hWh
  have h1 := (orbit_nonlinearity ro hro (fun g => R (Wh g)) hWO φ).2.2 m hRm
  have hI' : I ∈ charSupport (fun g (x : MulAction.orbit (SignGroup N) c) => φ (R (Wh g) x)) := by
    show coefficient (fun g => R (Wh' g)) I ≠ 0
    rw [coefficient_map]
    intro h0
    exact hc (congrFun h0 ⟨c, MulAction.mem_orbit_self c⟩)
  have h2 := (card_le_tableOrder _ hI').trans h1
  have h3 : ro ≤ max 1 (Finset.univ.sup fun c : Chan =>
      Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c))) := by
    have h4 : ro = Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c)) := by
      rw [hro, Nat.log_pow (by norm_num)]
    calc ro = Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c)) := h4
      _ ≤ Finset.univ.sup (fun c : Chan =>
            Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c))) :=
          Finset.le_sup (f := fun c : Chan =>
            Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c))) (Finset.mem_univ c)
      _ ≤ _ := le_max_right _ _
  exact h2.trans (Nat.mul_le_mul_right m h3)

theorem _root_.LTIntRelease.LTInt.Ch4.CGraph.Contract.order_le {v : Fin n} {r : ℕ} (hc : G.Contract N W v r) (m : ℕ)
    (hm : ∀ p ∈ G.pred v, tableOrder (W p) ≤ m) : tableOrder (W v) ≤ r * m := by
  cases hc with
  | affine L b h =>
    rw [tableOrder_le_iff]
    intro I hI
    have e : W v = fun g => L (fun p : G.pred v => W p.1 g) + b := funext h
    rw [e] at hI
    rcases charSupport_affine L b (fun g (p : G.pred v) => W p.1 g) hI with hI | hI
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (charSupport_tuple (fun (p : G.pred v) => W p.1) hI)
      rw [one_mul]
      exact (card_le_tableOrder _ hp).trans (hm p.1 p.2)
    · rw [Set.mem_singleton_iff.1 hI]
      simp
  | normalize p hp ρ s a L hs hW h =>
    rw [tableOrder_le_iff]
    intro I hI
    have e : W v = fun g => a (s (W p g)) • L (W p g) := funext h
    rw [e] at hI
    have := (charSupport_normalized ρ s a L hs (W p) hW).1 hI
    rw [one_mul]
    exact (card_le_tableOrder _ this).trans (hm p hp)
  | bilinear p q hp hq B h =>
    have e : W v = fun g => B (W p g) (W q g) := funext h
    rw [e]
    calc tableOrder (fun g => B (W p g) (W q g)) ≤ tableOrder (W p) + tableOrder (W q) :=
          tableOrder_bilinear B _ _
      _ ≤ m + m := add_le_add (hm p hp) (hm q hq)
      _ = 2 * m := by ring
  | pointwise p hp Chan eIn eOut φ hW horb h =>
    exact order_pointwise Chan eIn eOut φ hW horb h m (hm p hp)

end Local

/-! ### The order along the graph -/

variable {G : CGraph n} {W : ∀ v, SignGroup N → G.V v} {r : Fin n → ℕ}

/-- Item 6 of Theorem 379. -/
theorem order_le_bound (hC : ∀ v, G.isInput v = false → G.Contract N W v (r v)) :
    ∀ v : Fin n, tableOrder (W v) ≤ G.orderBound N r W v
  | v => by
    rw [CGraph.orderBound]
    by_cases hv : G.isInput v = true
    · rw [if_pos hv]
    · rw [if_neg hv]
      have hv' : G.isInput v = false := by simpa using hv
      refine (hC v hv').order_le _ (fun p hp => ?_)
      exact (order_le_bound hC p).trans
        (Finset.le_sup (f := fun p : G.pred v => G.orderBound N r W p.1)
          (Finset.mem_attach _ ⟨p, hp⟩))
termination_by v => v.val
decreasing_by exact G.pred_lt v p hp

/-- The bound of the order by the product of the multipliers along a path. -/
theorem orderBound_path (hC : ∀ v, G.isInput v = false → G.Contract N W v (r v)) (b : ℕ)
    (hb : ∀ u, G.isInput u = true → tableOrder (W u) ≤ b) :
    ∀ v : Fin n, G.orderBound N r W v = 0 ∨
      ∃ m, G.PathProd r v m ∧ G.orderBound N r W v ≤ b * m
  | v => by
    rw [CGraph.orderBound]
    by_cases hv : G.isInput v = true
    · rw [if_pos hv]
      exact Or.inr ⟨1, CGraph.PathProd.start v hv, by simpa using hb v hv⟩
    · rw [if_neg hv]
      have hv' : G.isInput v = false := by simpa using hv
      by_cases h0 : (G.pred v).attach.sup (fun p => G.orderBound N r W p.1) = 0
      · left
        rw [h0, mul_zero]
      · right
        have hne : (G.pred v).attach.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact h0 (by simp [hemp])
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (G.pred v).attach hne
          (fun p => G.orderBound N r W p.1)
        rw [hp] at h0 ⊢
        rcases orderBound_path hC b hb p.1 with h1 | ⟨m, hm, hle⟩
        · exact absurd h1 h0
        · refine ⟨r v * m, CGraph.PathProd.step p.1 v p.2 hv' m hm, ?_⟩
          calc r v * G.orderBound N r W p.1 ≤ r v * (b * m) := Nat.mul_le_mul_left _ hle
            _ = b * (r v * m) := by ring
termination_by v => v.val
decreasing_by exact G.pred_lt v p.1 p.2

/-- Item 7 of Theorem 379. -/
theorem path_of_support (hC : ∀ v, G.isInput v = false → G.Contract N W v (r v))
    (hb : ∀ u, G.isInput u = true → tableOrder (W u) ≤ 1) (v : Fin n) (I : Finset (Fin N))
    (hI : I ∈ charSupport (W v)) (hk : 1 ≤ I.card) :
    ∃ m, G.PathProd r v m ∧ I.card ≤ m := by
  have h1 : I.card ≤ G.orderBound N r W v :=
    (card_le_tableOrder _ hI).trans (order_le_bound hC v)
  rcases orderBound_path hC 1 hb v with h | ⟨m, hm, hle⟩
  · omega
  · exact ⟨m, hm, by omega⟩

theorem coefficient_truncTable {V : Type*} [AddCommGroup V] [Module ℝ V] (W : SignGroup N → V)
    (c : ℕ) (J : Finset (Fin N)) :
    coefficient (truncTable W c) J = if J.card < c then coefficient W J else 0 := by
  classical
  unfold truncTable
  rw [coefficient_sum]
  simp only [coefficient_character]
  rw [Finset.sum_ite_eq]
  simp

/-- Item 8 of Theorem 379. -/
theorem coefficient_zero_of_removal
    (W : ∀ v, SignGroup N → G.V v) (W' : ∀ v, SignGroup N → G.V v)
    (hC : ∀ v, G.isInput v = false → G.Contract N W' v (r v)) (B k : ℕ) (hB : 1 ≤ B)
    (hk : B < k) (v : Fin n) (hpath : ∀ m, G.PathProd r v m → m ≤ B)
    (hbd : ∀ u, G.isInput u = true → W' u = truncTable (W u) ⌈(k : ℝ) / B⌉₊)
    (I : Finset (Fin N)) (hI : I.card = k) : coefficient (W' v) I = 0 := by
  set c := ⌈(k : ℝ) / B⌉₊ with hc
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc1 : 1 ≤ c := Nat.ceil_pos.2 (div_pos hkpos hBpos)
  have hc2 : ((c : ℝ) - 1) * B < k := by
    have h1 : (c : ℝ) < k / B + 1 := Nat.ceil_lt_add_one (by positivity)
    exact (lt_div_iff₀ hBpos).1 (by linarith)
  have hc3 : (c - 1) * B < k := by
    have : (((c - 1 : ℕ) : ℝ)) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc1]; simp
    have h4 : (((c - 1) * B : ℕ) : ℝ) < k := by
      rw [Nat.cast_mul, this]
      exact hc2
    exact_mod_cast h4
  have hb : ∀ u, G.isInput u = true → tableOrder (W' u) ≤ c - 1 := by
    intro u hu
    rw [hbd u hu, tableOrder_le_iff]
    intro J hJ
    have h0 : coefficient (truncTable (W u) c) J ≠ 0 := hJ
    rw [coefficient_truncTable] at h0
    by_contra hlt
    rw [if_neg (by omega)] at h0
    exact h0 rfl
  by_contra hne
  have hmem : I ∈ charSupport (W' v) := hne
  have h1 : I.card ≤ G.orderBound N r W' v :=
    (card_le_tableOrder _ hmem).trans (order_le_bound hC v)
  rcases orderBound_path hC (c - 1) hb v with h | ⟨m, hm, hle⟩
  · omega
  · have := hpath m hm
    have h5 : (c - 1) * m ≤ (c - 1) * B := Nat.mul_le_mul_left _ this
    omega

end Contracts

end
end LTIntRelease.LTInt.Ch4
