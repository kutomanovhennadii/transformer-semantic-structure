/- Language and semantic patterns.
In the paper: Sections 2.11, 8.2; Appendices G.3, G.4.
Related paper statements: Theorem 181, Definition 182, Proposition 184, Proposition 185,
  Proposition 186, Theorem 747, Proposition 821, Corollary 823, Proposition 835. -/
import LTIntRelease.Chapter02.Revised.Masses

/- Identification and the predictive factor. -/

namespace LTIntRelease.LTInt.P01R

open LTIntRelease.LTInt.P01

noncomputable section

open Finset Matrix

/- Identification of the fragment operator. -/

section Identification

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]

/- Row sum at state s of the kernel. -/

def rowSum (K : Matrix S T ℝ) (s : S) : ℝ := ∑ t, K s t

/- Normalized row of the kernel. -/

def normRow (K : Matrix S T ℝ) (s : S) : T → ℝ := (rowSum K s)⁻¹ • K s

/- Point distribution. -/

def delta (s : S) : S → ℝ := fun s' => if s' = s then 1 else 0

/- Distribution on S. -/

def IsDist (π : S → ℝ) : Prop := (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1

omit [Fintype T] in
theorem delta_vecMul (K : Matrix S T ℝ) (s : S) : delta s ᵥ* K = K s := by
  ext t
  simp [delta, Matrix.vecMul, dotProduct]

omit [DecidableEq S] in
theorem tot_vecMul (π : S → ℝ) (K : Matrix S T ℝ) :
    tot (π ᵥ* K) = ∑ s, π s * rowSum K s := by
  simp only [tot, Matrix.vecMul, dotProduct, rowSum, Finset.mul_sum]
  exact Finset.sum_comm

theorem tot_add {T : Type*} [Fintype T] (v w : T → ℝ) : tot (v + w) = tot v + tot w := by
  simp [tot, Finset.sum_add_distrib]

omit [DecidableEq S] in
theorem tot_pos_of_dist (K : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s) {π : S → ℝ}
    (hπ : IsDist π) : 0 < tot (π ᵥ* K) := by
  rw [tot_vecMul]
  have hex : ∃ s, 0 < π s := by
    by_contra h
    push_neg at h
    have h0 : ∀ s, π s = 0 := fun s => le_antisymm (h s) (hπ.1 s)
    have := hπ.2
    simp [h0] at this
  obtain ⟨s0, hs0⟩ := hex
  exact Finset.sum_pos' (fun s _ => mul_nonneg (hπ.1 s) (le_of_lt (hK s)))
    ⟨s0, mem_univ _, mul_pos hs0 (hK s0)⟩

theorem fragOp_delta (K : Matrix S T ℝ) (s : S) : fragOp K (delta s) = normRow K s := by
  simp [fragOp, normRow, delta_vecMul, tot, rowSum]

theorem delta_isDist (s : S) : IsDist (delta s) := by
  refine ⟨fun s' => by unfold delta; split_ifs <;> norm_num, ?_⟩
  simp [delta]

omit [Fintype S] [DecidableEq S] in
theorem row_eq (K : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s) (s : S) (t : T) :
    K s t = rowSum K s * normRow K s t := by
  simp only [normRow, Pi.smul_apply, smul_eq_mul]
  field_simp [ne_of_gt (hK s)]

omit [DecidableEq S] in
/- Equality of the operators at a point is equality of cross products. -/
theorem fragOp_eq_iff_cross (K L : Matrix S T ℝ) {π : S → ℝ} (hK : 0 < tot (π ᵥ* K))
    (hL : 0 < tot (π ᵥ* L)) :
    fragOp K π = fragOp L π ↔
      ∀ t, (π ᵥ* K) t * tot (π ᵥ* L) = (π ᵥ* L) t * tot (π ᵥ* K) := by
  rw [funext_iff]
  refine forall_congr' (fun t => ?_)
  simp only [fragOp, Pi.smul_apply, smul_eq_mul]
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (ne_of_gt hK) (ne_of_gt hL)]

/- For two distinct normalized rows, the ratio of row sums is the same. -/

theorem pair_ratio (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s) (hL : ∀ s, 0 < rowSum L s)
    (hrow : ∀ s, normRow K s = normRow L s) {s s' : S} (hne : normRow K s ≠ normRow K s')
    (h : fragOp K ((1 / 2 : ℝ) • delta s + (1 / 2 : ℝ) • delta s') =
      fragOp L ((1 / 2 : ℝ) • delta s + (1 / 2 : ℝ) • delta s')) :
    rowSum K s * rowSum L s' = rowSum K s' * rowSum L s := by
  have hss' : s ≠ s' := fun e => hne (e ▸ rfl)
  set π := (1 / 2 : ℝ) • delta s + (1 / 2 : ℝ) • delta s' with hπ
  have hπd : IsDist π := by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [hπ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, delta]
      split_ifs <;> norm_num
    · simp [hπ, delta, Finset.sum_add_distrib, Finset.mul_sum]
      norm_num
  have hvK : π ᵥ* K = (1 / 2 : ℝ) • K s + (1 / 2 : ℝ) • K s' := by
    rw [hπ, Matrix.add_vecMul, Matrix.vecMul_smul, Matrix.vecMul_smul, delta_vecMul, delta_vecMul]
  have hvL : π ᵥ* L = (1 / 2 : ℝ) • L s + (1 / 2 : ℝ) • L s' := by
    rw [hπ, Matrix.add_vecMul, Matrix.vecMul_smul, Matrix.vecMul_smul, delta_vecMul, delta_vecMul]
  have htK : tot (π ᵥ* K) = (1 / 2) * rowSum K s + (1 / 2) * rowSum K s' := by
    rw [hvK, tot_add, tot_smul, tot_smul]; rfl
  have htL : tot (π ᵥ* L) = (1 / 2) * rowSum L s + (1 / 2) * rowSum L s' := by
    rw [hvL, tot_add, tot_smul, tot_smul]; rfl
  have hc := (fragOp_eq_iff_cross K L (tot_pos_of_dist K hK hπd) (tot_pos_of_dist L hL hπd)).mp h
  obtain ⟨t, ht⟩ : ∃ t, normRow K s t ≠ normRow K s' t := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  have hct := hc t
  rw [htK, htL, hvK, hvL] at hct
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hct
  rw [row_eq K hK s t, row_eq K hK s' t, row_eq L hL s t, row_eq L hL s' t,
    ← hrow s, ← hrow s'] at hct
  have key : (rowSum K s * rowSum L s' - rowSum K s' * rowSum L s) *
      (normRow K s t - normRow K s' t) = 0 := by
    linear_combination 4 * hct
  rcases mul_eq_zero.mp key with h1 | h1
  · linarith
  · exact absurd (sub_eq_zero.mp h1) ht

/- Identification of the kernel from its fragment operator. -/

/- Paper: Theorem 181 "Identification of the fragment operator" (Section 2.11);
   Corollary 823 "Ambiguity of normalization" (Appendix G.3). -/
theorem fragOp_identification (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s)
    (hL : ∀ s, 0 < rowSum L s) :
    (∀ π, IsDist π → fragOp K π = fragOp L π) ↔
      (∃ c : ℝ, 0 < c ∧ K = c • L) ∨ (∃ r : T → ℝ, ∀ s, normRow K s = r ∧ normRow L s = r) := by
  constructor
  · intro h
    have hrow : ∀ s, normRow K s = normRow L s := by
      intro s
      rw [← fragOp_delta, ← fragOp_delta]
      exact h _ (delta_isDist s)
    by_cases hall : ∀ s s', normRow K s = normRow K s'
    · by_cases hS : Nonempty S
      · obtain ⟨s0⟩ := hS
        right
        exact ⟨normRow K s0, fun s => ⟨hall s s0, (hrow s).symm.trans (hall s s0)⟩⟩
      · left
        refine ⟨1, one_pos, ?_⟩
        ext s t
        exact absurd ⟨s⟩ hS
    · push_neg at hall
      obtain ⟨s0, s1, h01⟩ := hall
      have pr : ∀ s s', normRow K s ≠ normRow K s' →
          rowSum K s * rowSum L s' = rowSum K s' * rowSum L s :=
        fun s s' hne => pair_ratio K L hK hL hrow hne (h _ (by
          refine ⟨fun x => ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, delta]
            split_ifs <;> norm_num
          · have hss' : s ≠ s' := fun e => hne (e ▸ rfl)
            simp [delta, Finset.sum_add_distrib, Finset.mul_sum]
            norm_num))
      have ratio : ∀ s, rowSum K s * rowSum L s0 = rowSum K s0 * rowSum L s := by
        intro s
        by_cases hs : normRow K s = normRow K s0
        · have hs1 : normRow K s ≠ normRow K s1 := hs ▸ h01
          have h1 := pr s s1 hs1
          have h2 := pr s0 s1 h01
          apply mul_right_cancel₀ (ne_of_gt (hL s1))
          linear_combination rowSum L s0 * h1 - rowSum L s * h2
        · exact pr s s0 hs
      left
      refine ⟨rowSum K s0 / rowSum L s0, div_pos (hK s0) (hL s0), ?_⟩
      ext s t
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [row_eq K hK s t, row_eq L hL s t, ← hrow s]
      have hl0 := ne_of_gt (hL s0)
      field_simp
      linear_combination normRow K s t * ratio s
  · rintro (⟨c, hc, rfl⟩ | ⟨r, hr⟩) π hπ
    · exact (fragOp_projective L π hc).2
    · have hform : ∀ M : Matrix S T ℝ, (∀ s, 0 < rowSum M s) → (∀ s, normRow M s = r) →
          fragOp M π = r := by
        intro M hM hMr
        have hv : π ᵥ* M = (∑ s, π s * rowSum M s) • r := by
          ext t
          simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [row_eq M hM s t, hMr s]
          ring
        have hpos := tot_pos_of_dist M hM hπ
        rw [tot_vecMul] at hpos
        unfold fragOp
        rw [tot_vecMul, hv, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
      rw [hform K hK (fun s => (hr s).1), hform L hL (fun s => (hr s).2)]

/- Interior test distributions π_i = (1 − η)δ_i + ηu. -/

def basePt (u : S → ℝ) (η : ℝ) (i : S) : S → ℝ := (1 - η) • delta i + η • u

/- The bilinear form whose diagonal is the cross difference in coordinate t. -/

def crossForm (K L : Matrix S T ℝ) (t : T) : (S → ℝ) →ₗ[ℝ] (S → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (x ᵥ* K) t * tot (y ᵥ* L) - (x ᵥ* L) t * tot (y ᵥ* K))
    (fun x x' y => by simp only [Matrix.add_vecMul, Pi.add_apply]; ring)
    (fun c x y => by simp only [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Matrix.add_vecMul, tot_add]; ring)
    (fun c x y => by simp only [Matrix.vecMul_smul, tot_smul, smul_eq_mul]; ring)

omit [DecidableEq S] in
theorem crossForm_apply (K L : Matrix S T ℝ) (t : T) (x y : S → ℝ) :
    crossForm K L t x y = (x ᵥ* K) t * tot (y ᵥ* L) - (x ᵥ* L) t * tot (y ᵥ* K) := rfl

theorem basePt_isDist (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) (hu1 : ∑ s, u s = 1) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (i : S) : IsDist (basePt u η i) := by
  refine ⟨fun s => ?_, ?_⟩
  · simp only [basePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, delta]
    have := hu s
    split_ifs <;> nlinarith
  · simp only [basePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu1]
    simp [delta]

omit [DecidableEq S] in
theorem mid_isDist {x y : S → ℝ} (hx : IsDist x) (hy : IsDist y) :
    IsDist ((1 / 2 : ℝ) • (x + y)) := by
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have := hx.1 s; have := hy.1 s
    positivity
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      hx.2, hy.2]
    norm_num

/- Decomposition of a distribution in terms of the points π_i. -/

theorem dist_decomp (u : S → ℝ) (hu1 : ∑ s, u s = 1) {η : ℝ} (hη1 : η < 1) {π : S → ℝ}
    (hπ : ∑ s, π s = 1) :
    π = ∑ i, ((π i - η * u i) / (1 - η)) • basePt u η i := by
  have h1η : (1 - η) ≠ 0 := by linarith
  ext s
  simp only [Finset.sum_apply, Pi.smul_apply, basePt, Pi.add_apply, smul_eq_mul, delta,
    mul_add, Finset.sum_add_distrib]
  have e1 : ∑ i, (π i - η * u i) / (1 - η) * ((1 - η) * if s = i then 1 else 0) =
      π s - η * u s := by
    rw [Finset.sum_eq_single s]
    · simp only [if_pos rfl, mul_one]
      field_simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (mem_univ _) h
  have e2 : ∑ i, (π i - η * u i) / (1 - η) * (η * u s) = η * u s := by
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ, hu1]
    field_simp
  rw [e1, e2]
  ring

/- Equality at the n(n+1)/2 points π_i and (π_i + π_j)/2 implies equality on all distributions. -/

/- Paper: Theorem 181 "Identification of the fragment operator" (Section 2.11);
   Corollary 823 "Ambiguity of normalization" (Appendix G.3). -/
theorem fragOp_identification_finite (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s)
    (hL : ∀ s, 0 < rowSum L s) (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) (hu1 : ∑ s, u s = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hpts : ∀ i, fragOp K (basePt u η i) = fragOp L (basePt u η i))
    (hmid : ∀ i j, fragOp K ((1 / 2 : ℝ) • (basePt u η i + basePt u η j)) =
      fragOp L ((1 / 2 : ℝ) • (basePt u η i + basePt u η j))) :
    ∀ π, IsDist π → fragOp K π = fragOp L π := by
  have hd : ∀ i, IsDist (basePt u η i) := basePt_isDist u hu hu1 hη0 hη1
  -- The diagonal of the form vanishes at points where the operators agree.
  have diag : ∀ x, IsDist x → fragOp K x = fragOp L x → ∀ t, crossForm K L t x x = 0 := by
    intro x hx he t
    rw [crossForm_apply]
    have := (fragOp_eq_iff_cross K L (tot_pos_of_dist K hK hx) (tot_pos_of_dist L hL hx)).mp he t
    linarith
  have sym0 : ∀ t i j, crossForm K L t (basePt u η i) (basePt u η j) +
      crossForm K L t (basePt u η j) (basePt u η i) = 0 := by
    intro t i j
    have hm := diag _ (mid_isDist (hd i) (hd j)) (hmid i j) t
    have hi := diag _ (hd i) (hpts i) t
    have hj := diag _ (hd j) (hpts j) t
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] at hm
    linarith
  intro π hπ
  have hzero : ∀ t, crossForm K L t π π = 0 := by
    intro t
    obtain ⟨c, hc⟩ : ∃ c : S → ℝ, ∀ i, c i = (π i - η * u i) / (1 - η) := ⟨_, fun _ => rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : S → S → ℝ, ∀ i j,
        B i j = crossForm K L t (basePt u η i) (basePt u η j) := ⟨_, fun _ _ => rfl⟩
    have hdec : π = ∑ i, c i • basePt u η i := by
      simp only [hc]
      exact dist_decomp u hu1 hη1 hπ.2
    have sB : ∀ i j, B i j + B j i = 0 := fun i j => by rw [hB, hB]; exact sym0 t i j
    have expand : crossForm K L t π π = ∑ i, ∑ j, c i * c j * B i j := by
      conv_lhs => rw [hdec]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← hB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    have hsw : ∑ i, ∑ j, c i * c j * B i j = ∑ i, ∑ j, c i * c j * B j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    have h2 : ∑ i, ∑ j, c i * c j * B i j + ∑ i, ∑ j, c i * c j * B j i = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [← mul_add, sB i j, mul_zero]
    rw [expand]
    linarith [hsw, h2]
  rw [fragOp_eq_iff_cross K L (tot_pos_of_dist K hK hπ) (tot_pos_of_dist L hL hπ)]
  intro t
  have := hzero t
  rw [crossForm_apply] at this
  linarith

/- In the second identification case, row sums are not identified. -/

/- Paper: Theorem 181 "Identification of the fragment operator" (Section 2.11);
   Corollary 823 "Ambiguity of normalization" (Appendix G.3). -/
theorem rowSums_not_identified (r : T → ℝ) (hr : ∑ t, r t = 1) (k k' : S → ℝ)
    (hk : ∀ s, 0 < k s) (hk' : ∀ s, 0 < k' s) {π : S → ℝ} (hπ : IsDist π) :
    fragOp (Matrix.of fun s t => k s * r t) π = fragOp (Matrix.of fun s t => k' s * r t) π := by
  have hrs : ∀ k : S → ℝ, (∀ s, 0 < k s) → ∀ s, rowSum (Matrix.of fun s t => k s * r t) s = k s := by
    intro k _ s
    simp [rowSum, ← Finset.mul_sum, hr]
  have hK : ∀ s, 0 < rowSum (Matrix.of fun s t => k s * r t) s := fun s => by rw [hrs k hk s]; exact hk s
  have hK' : ∀ s, 0 < rowSum (Matrix.of fun s t => k' s * r t) s := fun s => by
    rw [hrs k' hk' s]; exact hk' s
  have hnr : ∀ k : S → ℝ, (∀ s, 0 < k s) → ∀ s, normRow (Matrix.of fun s t => k s * r t) s = r := by
    intro k hk s
    ext t
    simp only [normRow, Pi.smul_apply, smul_eq_mul, hrs k hk s, Matrix.of_apply]
    field_simp [ne_of_gt (hk s)]
  exact (fragOp_identification _ _ hK hK').mpr (Or.inr ⟨r, fun s => ⟨hnr k hk s, hnr k' hk' s⟩⟩) π hπ

end Identification

/- The predictive factor. -/

section Predictive

variable {X H P : Type*} [Fintype X]

omit [Fintype X] in
/- Laws are determined by h precisely when ker h ⊆ ker 𝖲. The space P of laws is nonempty. -/

/- Paper: Definition 182 "Predictive factor" (Section 2.11);
   Proposition 184 "Universal property of the predictive factor" (Section 2.11). -/
theorem predictive_factor_iff [Nonempty P] (Sf : X → P) (h : X → H) :
    (∃ G : H → P, ∀ x, Sf x = G (h x)) ↔ ∀ x x', h x = h x' → Sf x = Sf x' := by
  classical
  constructor
  · rintro ⟨G, hG⟩ x x' hxx'
    rw [hG x, hG x', hxx']
  · intro hker
    refine ⟨fun η => if hη : ∃ x, h x = η then Sf hη.choose else Classical.arbitrary P, ?_⟩
    intro x
    have hη : ∃ x', h x' = h x := ⟨x, rfl⟩
    simp only [dif_pos hη]
    exact (hker _ _ hη.choose_spec).symm

omit [Fintype X] in
/- Equivalent factorization: there is a unique g : im h → im 𝖲 with 𝖲 = g ∘ h. -/

/- Paper: Proposition 184 "Universal property of the predictive factor" (Section 2.11);
   Theorem 747 "Correspondence of observable responses" (Section 8.2). -/
theorem predictive_factor_unique (Sf : X → P) (h : X → H)
    (hker : ∀ x x', h x = h x' → Sf x = Sf x') :
    ∃! g : Set.range h → Set.range Sf, ∀ x, g ⟨h x, ⟨x, rfl⟩⟩ = ⟨Sf x, ⟨x, rfl⟩⟩ := by
  classical
  let g : Set.range h → Set.range Sf := fun y => ⟨Sf y.2.choose, ⟨y.2.choose, rfl⟩⟩
  have hg : ∀ x, g ⟨h x, ⟨x, rfl⟩⟩ = ⟨Sf x, ⟨x, rfl⟩⟩ := by
    intro x
    apply Subtype.ext
    exact hker _ _ (show h x ∈ Set.range h from ⟨x, rfl⟩).choose_spec
  refine ⟨g, hg, fun g' hg' => ?_⟩
  funext y
  obtain ⟨_, ⟨x, rfl⟩⟩ := y
  exact (hg' x).trans (hg x).symm

/- The predictive factor and its minimality property. -/

/- Paper: Proposition 184 "Universal property of the predictive factor" (Section 2.11). -/
theorem predictive_factor_card (Sf : X → P) (h : X → H)
    (hker : ∀ x x', h x = h x' → Sf x = Sf x') :
    Nat.card (Set.range Sf) ≤ Nat.card (Set.range h) := by
  obtain ⟨g, hg, -⟩ := predictive_factor_unique Sf h hker
  apply Nat.card_le_card_of_surjective g
  rintro ⟨_, ⟨x, rfl⟩⟩
  exact ⟨⟨h x, ⟨x, rfl⟩⟩, hg x⟩

/- Entropy of the image. -/

theorem negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  simp only [Real.negMulLog]
  have h1 : a * Real.log a ≤ a * Real.log (a + b) := by
    rcases ha.lt_or_eq with ha' | ha'
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log ha' (by linarith)) ha
    · rw [← ha']; simp
  have h2 : b * Real.log b ≤ b * Real.log (a + b) := by
    rcases hb.lt_or_eq with hb' | hb'
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hb' (by linarith)) hb
    · rw [← hb']; simp
  nlinarith

theorem negMulLog_add_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog (a + b) < Real.negMulLog a + Real.negMulLog b := by
  simp only [Real.negMulLog]
  have h1 : a * Real.log a < a * Real.log (a + b) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log ha (by linarith)) ha
  have h2 : b * Real.log b ≤ b * Real.log (a + b) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hb (by linarith)) hb.le
  nlinarith

theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.negMulLog (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.negMulLog (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => ha i (mem_insert_of_mem hi))
    calc Real.negMulLog (a j + ∑ i ∈ s, a i)
        ≤ Real.negMulLog (a j) + Real.negMulLog (∑ i ∈ s, a i) :=
          negMulLog_add_le (ha j (mem_insert_self j s)) hs
      _ ≤ Real.negMulLog (a j) + ∑ i ∈ s, Real.negMulLog (a i) := by
          have := ih (fun i hi => ha i (mem_insert_of_mem hi))
          linarith

/- Equality in subadditivity: at most one positive summand. -/

theorem negMulLog_sum_eq_iff {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.negMulLog (∑ i ∈ s, a i) = ∑ i ∈ s, Real.negMulLog (a i) ↔
      ∀ i ∈ s, ∀ j ∈ s, 0 < a i → 0 < a j → i = j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have hak := ha k (mem_insert_self k s)
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha'
    rw [sum_insert hk, sum_insert hk]
    have hle1 := negMulLog_add_le hak hs
    have hle2 := negMulLog_sum_le s a ha'
    constructor
    · intro heq
      have e2 : Real.negMulLog (∑ i ∈ s, a i) = ∑ i ∈ s, Real.negMulLog (a i) := by linarith
      have e1 : Real.negMulLog (a k + ∑ i ∈ s, a i) =
          Real.negMulLog (a k) + Real.negMulLog (∑ i ∈ s, a i) := by linarith
      have hIH := (ih ha').mp e2
      -- If a k > 0, every summand indexed by s vanishes.
      have hzero : 0 < a k → ∀ j ∈ s, a j = 0 := by
        intro hpos j hj
        by_contra hne
        have hjpos : 0 < a j := lt_of_le_of_ne (ha' j hj) (Ne.symm hne)
        have hspos : 0 < ∑ i ∈ s, a i :=
          lt_of_lt_of_le hjpos (Finset.single_le_sum ha' hj)
        have := negMulLog_add_lt hpos hspos
        linarith
      intro i hi j hj hai haj
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · rfl
      · exact absurd (hzero hai j hj') (ne_of_gt haj)
      · exact absurd (hzero haj i hi') (ne_of_gt hai)
      · exact hIH i hi' j hj' hai haj
    · intro hcond
      have hIH : Real.negMulLog (∑ i ∈ s, a i) = ∑ i ∈ s, Real.negMulLog (a i) :=
        (ih ha').mpr (fun i hi j hj => hcond i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      rcases hak.lt_or_eq with hpos | hz
      · have hz' : ∀ j ∈ s, a j = 0 := by
          intro j hj
          by_contra hne
          have hjpos : 0 < a j := lt_of_le_of_ne (ha' j hj) (Ne.symm hne)
          have := hcond k (mem_insert_self k s) j (mem_insert_of_mem hj) hpos hjpos
          exact hk (this ▸ hj)
        have hs0 : ∑ i ∈ s, a i = 0 := Finset.sum_eq_zero hz'
        rw [hs0, add_zero, ← hIH, hs0]
        simp
      · rw [← hz, zero_add, Real.negMulLog_zero, zero_add, hIH]

/- Entropy of the image f(X) under probability ρ. -/

def entImage {B : Type*} [DecidableEq B] (ρ : X → ℝ) (f : X → B) : ℝ :=
  ∑ b ∈ univ.image f, Real.negMulLog (∑ x ∈ univ.filter (fun x => f x = b), ρ x)

/- Regrouping entropy for the factorization f = g ∘ h. -/

theorem entImage_comp {B C : Type*} [DecidableEq B] [DecidableEq C] (ρ : X → ℝ) (h : X → B)
    (g : B → C) :
    entImage ρ (g ∘ h) = ∑ z ∈ (univ.image h).image g,
      Real.negMulLog (∑ b ∈ (univ.image h).filter (fun b => g b = z),
        ∑ x ∈ univ.filter (fun x => h x = b), ρ x) := by
  unfold entImage
  rw [Finset.image_image]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1
  rw [Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x => (g ∘ h) x = z))
    (t := (univ.image h).filter (fun b => g b = z)) (g := h) ?_ ρ |>.symm]
  · refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, Function.comp] at hb ⊢
    constructor
    · exact fun hx => hx.2
    · intro hx; exact ⟨by rw [hx]; exact hb.2, hx⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, Function.comp, mem_image] at hx ⊢
    exact ⟨⟨x, rfl⟩, hx⟩

/- H_ρ(𝖲(X)) ≤ H_ρ(h(X)); equality holds precisely when h and 𝖲 correspond bijectively on the support of ρ. -/

/- Paper: Proposition 184 "Universal property of the predictive factor" (Section 2.11). -/
theorem predictive_factor_entropy [DecidableEq H] [DecidableEq P] [Nonempty P] (ρ : X → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x)
    (Sf : X → P) (h : X → H) (hker : ∀ x x', h x = h x' → Sf x = Sf x') :
    entImage ρ Sf ≤ entImage ρ h ∧
      (entImage ρ Sf = entImage ρ h ↔
        ∀ x x', 0 < ρ x → 0 < ρ x' → Sf x = Sf x' → h x = h x') := by
  classical
  obtain ⟨G, hG⟩ := (predictive_factor_iff Sf h).mpr hker
  have hSf : Sf = G ∘ h := funext hG
  set p : H → ℝ := fun b => ∑ x ∈ univ.filter (fun x => h x = b), ρ x with hp
  have hp0 : ∀ b, 0 ≤ p b := fun b => Finset.sum_nonneg (fun x _ => hρ x)
  have hent : entImage ρ Sf = ∑ z ∈ (univ.image h).image G,
      Real.negMulLog (∑ b ∈ (univ.image h).filter (fun b => G b = z), p b) := by
    rw [hSf, entImage_comp]
  have hh : entImage ρ h = ∑ z ∈ (univ.image h).image G,
      ∑ b ∈ (univ.image h).filter (fun b => G b = z), Real.negMulLog (p b) := by
    unfold entImage
    rw [Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem G hb)]
  have hle : ∀ z ∈ (univ.image h).image G,
      Real.negMulLog (∑ b ∈ (univ.image h).filter (fun b => G b = z), p b) ≤
        ∑ b ∈ (univ.image h).filter (fun b => G b = z), Real.negMulLog (p b) :=
    fun z _ => negMulLog_sum_le _ _ (fun b _ => hp0 b)
  refine ⟨by rw [hent, hh]; exact Finset.sum_le_sum hle, ?_⟩
  rw [hent, hh, Finset.sum_eq_sum_iff_of_le hle]
  -- Positive mass of class b means that the class contains a point in the support.
  have hpos : ∀ b, 0 < p b ↔ ∃ x, h x = b ∧ 0 < ρ x := by
    intro b
    constructor
    · intro hb
      by_contra hne
      push_neg at hne
      have : p b = 0 := Finset.sum_eq_zero (fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx
        exact le_antisymm (hne x hx) (hρ x))
      linarith
    · rintro ⟨x, hx, hρx⟩
      exact lt_of_lt_of_le hρx (Finset.single_le_sum (fun y _ => hρ y)
        (by simp [hx] : x ∈ univ.filter (fun y => h y = b)))
  constructor
  · intro hall x x' hx hx' hS
    have hz : G (h x) ∈ (univ.image h).image G := mem_image_of_mem G (mem_image_of_mem h (mem_univ x))
    have hcond := (negMulLog_sum_eq_iff _ _ (fun b _ => hp0 b)).mp (hall _ hz)
    have hmx : h x ∈ (univ.image h).filter (fun b => G b = G (h x)) :=
      mem_filter.mpr ⟨mem_image_of_mem h (mem_univ x), rfl⟩
    have hmx' : h x' ∈ (univ.image h).filter (fun b => G b = G (h x)) :=
      mem_filter.mpr ⟨mem_image_of_mem h (mem_univ x'), by rw [← hG x', ← hG x, hS]⟩
    exact hcond (h x) hmx (h x') hmx' ((hpos _).mpr ⟨x, rfl, hx⟩) ((hpos _).mpr ⟨x', rfl, hx'⟩)
  · intro hcond z _
    rw [negMulLog_sum_eq_iff _ _ (fun b _ => hp0 b)]
    intro b hb b' hb' hpb hpb'
    obtain ⟨x, rfl, hx⟩ := (hpos b).mp hpb
    obtain ⟨x', rfl, hx'⟩ := (hpos b').mp hpb'
    simp only [mem_filter] at hb hb'
    exact hcond x x' hx hx' (by rw [hG x, hG x', hb.2, hb'.2])

end Predictive

/- Ordering the three equivalences. -/

section ThreeEquiv

universe u v w t

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

variable (S : Signature.{u,v,w} Q C) (O : ∀ q, C q → Y q)

variable {X Cc Lw : Type*} {q : Q} (sx : X → C q) (Sf : X → Cc → Lw)

/- Attribute equivalence refines context equivalence: ≡_attr ⊆ ≡_ctx. -/

/- Paper: Proposition 185 "Order of the three equivalences" (Section 2.11). -/
theorem attr_sub_ctx {x x' : X} (h : sx x = sx x') :
    ContextEquiv S O q (some (sx x)) (some (sx x')) := by
  rw [h]; exact contextEquiv_refl S O q _

/- If the laws depend on a prefix through its content class, then ≡_ctx ⊆ ≡_law. -/

/- Paper: Proposition 185 "Order of the three equivalences" (Section 2.11);
   Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem ctx_sub_law
    (hG : ∃ G : Quotient (contextEquiv_setoid S O q) → Cc → Lw,
      ∀ x c, Sf x c = G (Quotient.mk _ (sx x)) c)
    {x x' : X} (h : ContextEquiv S O q (some (sx x)) (some (sx x'))) : Sf x = Sf x' := by
  obtain ⟨G, hG⟩ := hG
  funext c
  rw [hG x c, hG x' c, Quotient.sound (s := contextEquiv_setoid S O q) h]

/- If each context in a sufficient system is expressed by a text context, then ≡_law ⊆ ≡_ctx. -/

/- Paper: Proposition 185 "Order of the three equivalences" (Section 2.11);
   Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem law_sub_ctx (K : ContextSystem S)
    (hK : ∀ q (a b : C q), KEquiv S O K q (some a) (some b) ↔ ContextEquiv S O q (some a) (some b))
    (hexpr : ∀ r (D : Option (C q) → Option (C r)), K.K q r D →
      ∃ (c : Cc) (Γ : Lw → Option (Y r)), ∀ x, (D (some (sx x))).map (O r) = Γ (Sf x c))
    {x x' : X} (h : Sf x = Sf x') : ContextEquiv S O q (some (sx x)) (some (sx x')) := by
  rw [← hK]
  intro r D hD
  obtain ⟨c, Γ, hΓ⟩ := hexpr r D hD
  rw [hΓ x, hΓ x', h]

/- Without the preceding two hypotheses the relations are incomparable, and even ≡_attr need not imply ≡_law. Example: one type with carrier Bool, no operations and identity observation. -/

def toySig : Signature Unit (fun _ => Bool) where
  Op _ := Empty
  arity := fun e => e.elim
  arg := fun e => e.elim
  run := fun e => e.elim

theorem toy_contextEquiv_iff (a b : Bool) :
    ContextEquiv toySig (fun _ (x : Bool) => x) () (some a) (some b) ↔ a = b := by
  constructor
  · intro h
    have := contextEquiv_observe toySig (fun _ (x : Bool) => x) h
    simpa using this
  · rintro rfl; exact contextEquiv_refl _ _ _ _

/- Paper: Proposition 185 "Order of the three equivalences" (Section 2.11). -/
theorem three_equiv_incomparable :
    -- Attribute equivalence need not imply law equivalence: identical content, different laws.
    (∃ (sx : Bool → Bool) (Sf : Bool → Unit → Bool), sx false = sx true ∧ Sf false ≠ Sf true) ∧
    -- `≡_ctx ⊄ ≡_law`
    (∃ (sx : Bool → Bool) (Sf : Bool → Unit → Bool),
      ContextEquiv toySig (fun _ (x : Bool) => x) () (some (sx false)) (some (sx true)) ∧
        Sf false ≠ Sf true) ∧
    -- Law equivalence need not imply context equivalence: equal laws, nonequivalent contents.
    (∃ (sx : Bool → Bool) (Sf : Bool → Unit → Bool), Sf false = Sf true ∧
      ¬ ContextEquiv toySig (fun _ (x : Bool) => x) () (some (sx false)) (some (sx true))) := by
  refine ⟨⟨fun _ => true, fun b _ => b, rfl, ?_⟩, ⟨fun _ => true, fun b _ => b, ?_, ?_⟩,
    ⟨id, fun _ _ => true, rfl, ?_⟩⟩
  · intro h; have := congrFun h (); simp at this
  · exact contextEquiv_refl _ _ _ _
  · intro h; have := congrFun h (); simp at this
  · rw [toy_contextEquiv_iff]; simp

end ThreeEquiv

/- Linear identifiability of a joint object. -/

section LinearIdent

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (Kl : E →ₗ[ℝ] F) (V : Submodule ℝ E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/- The restriction of Kl to V is injective when σ > 0. -/
theorem restrict_injective {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) :
    Function.Injective (Kl.domRestrict V) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h := hK v v.2
  rw [LinearMap.domRestrict_apply] at hv
  rw [hv, norm_zero] at h
  have : ‖(v : E)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (v : E)]) (norm_nonneg _)
  exact Subtype.ext (norm_eq_zero.mp this)

/- The image Kl(V). -/

abbrev rangeV : Submodule ℝ F := LinearMap.range (Kl.domRestrict V)

/- The pseudoinverse of injective Kl restricted to V: orthogonal projection onto the image followed by the inverse map into V. -/

/- Paper: Proposition 186 "Linear identifiability of the joint distribution" (Section 2.11). -/
def pinvV {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) : F →ₗ[ℝ] E :=
  haveI : CompleteSpace (rangeV Kl V) := FiniteDimensional.complete ℝ _
  V.subtype ∘ₗ ((LinearEquiv.ofInjective _ (restrict_injective Kl V hσ hK)).symm.toLinearMap ∘ₗ
    (rangeV Kl V).orthogonalProjection.toLinearMap)

variable {Kl V}

theorem pinvV_mem {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) (z : F) :
    pinvV Kl V hσ hK z ∈ V := by
  simp [pinvV]

theorem K_pinvV {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) (z : F) :
    haveI : CompleteSpace (rangeV Kl V) := FiniteDimensional.complete ℝ _
    Kl (pinvV Kl V hσ hK z) = ((rangeV Kl V).orthogonalProjection z : F) := by
  haveI : CompleteSpace (rangeV Kl V) := FiniteDimensional.complete ℝ _
  simp only [pinvV, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe]
  have := LinearEquiv.ofInjective_symm_apply (f := Kl.domRestrict V)
    (h := restrict_injective Kl V hσ hK) ((rangeV Kl V).orthogonalProjection z)
  rw [LinearMap.domRestrict_apply] at this
  exact this

/- Left inverse: (Kl|_V)^+ Kl v = v for v ∈ V. -/

/- Paper: Proposition 186 "Linear identifiability of the joint distribution" (Section 2.11). -/
theorem pinvV_left_inv {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) {v : E}
    (hv : v ∈ V) : pinvV Kl V hσ hK (Kl v) = v := by
  haveI : CompleteSpace (rangeV Kl V) := FiniteDimensional.complete ℝ _
  have hmem : Kl v ∈ rangeV Kl V := ⟨⟨v, hv⟩, rfl⟩
  have hp : (rangeV Kl V).orthogonalProjection (Kl v) = ⟨Kl v, hmem⟩ :=
    Submodule.orthogonalProjection_mem_subspace_eq_self ⟨Kl v, hmem⟩
  simp only [pinvV, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, hp]
  have : (LinearEquiv.ofInjective _ (restrict_injective Kl V hσ hK)) ⟨v, hv⟩ = ⟨Kl v, hmem⟩ := rfl
  rw [← this, LinearEquiv.symm_apply_apply]
  rfl

/- The pseudoinverse norm is at most 1/σ. -/

/- Paper: Proposition 186 "Linear identifiability of the joint distribution" (Section 2.11). -/
theorem norm_pinvV_le {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) (z : F) :
    ‖pinvV Kl V hσ hK z‖ ≤ ‖z‖ / σ := by
  haveI : CompleteSpace (rangeV Kl V) := FiniteDimensional.complete ℝ _
  have h1 := hK _ (pinvV_mem hσ hK z)
  rw [K_pinvV hσ hK z] at h1
  have h2 : ‖((rangeV Kl V).orthogonalProjection z : F)‖ ≤ ‖z‖ := by
    have := (rangeV Kl V).orthogonalProjection.le_of_opNorm_le
      (Submodule.orthogonalProjection_norm_le (rangeV Kl V)) z
    simpa using this
  rw [le_div_iff₀ hσ]
  linarith

/- (Kl|_V)^+ z is the least-squares solution on V. -/

/- Paper: Proposition 186 "Linear identifiability of the joint distribution" (Section 2.11). -/
theorem pinvV_least_squares {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖) (z : F)
    {v : E} (hv : v ∈ V) : ‖z - Kl (pinvV Kl V hσ hK z)‖ ≤ ‖z - Kl v‖ := by
  haveI : CompleteSpace (rangeV Kl V) := FiniteDimensional.complete ℝ _
  rw [K_pinvV hσ hK z, Submodule.orthogonalProjection_minimal]
  have hmem : Kl v ∈ rangeV Kl V := ⟨⟨v, hv⟩, rfl⟩
  exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨Kl v, hmem⟩ : rangeV Kl V)

/- The estimate R̂ = R₀ + (Kl|_V)^+(q − KlR₀) satisfies ‖R̂ − R(x)‖ ≤ ‖q − KlR(x)‖/σ; if q = KlR(x), then R̂ = R(x). -/

/- Paper: Proposition 186 "Linear identifiability of the joint distribution" (Section 2.11);
   Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem linear_identifiability {σ : ℝ} (hσ : 0 < σ) (hK : ∀ v ∈ V, σ * ‖v‖ ≤ ‖Kl v‖)
    (R0 Rx : E) (hRx : Rx - R0 ∈ V) (q : F) :
    ‖(R0 + pinvV Kl V hσ hK (q - Kl R0)) - Rx‖ ≤ ‖q - Kl Rx‖ / σ ∧
      R0 + pinvV Kl V hσ hK (Kl Rx - Kl R0) = Rx := by
  have key : (R0 + pinvV Kl V hσ hK (q - Kl R0)) - Rx = pinvV Kl V hσ hK (q - Kl Rx) := by
    have hl := pinvV_left_inv hσ hK hRx
    have e : q - Kl R0 = (q - Kl Rx) + Kl (Rx - R0) := by rw [map_sub]; abel
    rw [e, map_add, hl]
    abel
  refine ⟨by rw [key]; exact norm_pinvV_le hσ hK _, ?_⟩
  have := pinvV_left_inv hσ hK hRx
  rw [← map_sub, this]
  abel

end LinearIdent

end

end LTIntRelease.LTInt.P01R

