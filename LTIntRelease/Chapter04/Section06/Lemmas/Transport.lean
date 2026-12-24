/- Auxiliary lemmas for the proof of Theorem 424 (Section 4.6). They are not statements of the paper;
the statement is in `Section06.lean`. -/
import LTIntRelease.Chapter04.Section06.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u

/-! ### Transport plans and weak duality -/

section Plans
variable {α : Type*}

theorem posPart_apply (ω : α →₀ ℝ) (x : α) : posPart ω x = max (ω x) 0 :=
  Finsupp.mapRange_apply

theorem negPart_apply (ω : α →₀ ℝ) (x : α) : negPart ω x = max (-ω x) 0 :=
  Finsupp.mapRange_apply

theorem posPart_sub_negPart (ω : α →₀ ℝ) (x : α) : posPart ω x - negPart ω x = ω x := by
  rw [posPart_apply, negPart_apply]
  exact max_zero_sub_max_neg_zero_eq_self _

theorem sum_split (ω : α →₀ ℝ) (f : α → ℝ) :
    ω.sum (fun x w => w * f x) =
      (posPart ω).sum (fun x w => w * f x) - (negPart ω).sum (fun x w => w * f x) := by
  have hs1 : (posPart ω).support ⊆ ω.support := fun x hx => by
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h
    apply hx
    simp [posPart_apply, h]
  have hs2 : (negPart ω).support ⊆ ω.support := fun x hx => by
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h
    apply hx
    simp [negPart_apply, h]
  rw [Finsupp.sum_of_support_subset _ hs1 (fun x w => w * f x) (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset _ hs2 (fun x w => w * f x) (fun _ _ => zero_mul _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sub_mul, posPart_sub_negPart]

theorem eq_zero_of_sum_zero (w : α →₀ ℝ) (hw : ∀ x, 0 ≤ w x) (h : w.sum (fun _ c => c) = 0) :
    w = 0 := by
  ext x
  by_contra hx
  have hmem : x ∈ w.support := Finsupp.mem_support_iff.2 hx
  have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hw y).1 h x hmem
  exact hx this

theorem plan_exists (ω : α →₀ ℝ) (h0 : ω.sum (fun _ w => w) = 0) : ∃ π, IsPlan ω π := by
  classical
  have hpn : ∀ x, 0 ≤ posPart ω x := fun x => by rw [posPart_apply]; exact le_max_right _ _
  have hnn : ∀ x, 0 ≤ negPart ω x := fun x => by rw [negPart_apply]; exact le_max_right _ _
  have hM : (posPart ω).sum (fun _ w => w) = (negPart ω).sum (fun _ w => w) := by
    have := sum_split ω (fun _ => 1)
    simp only [mul_one] at this
    linarith
  by_cases hM0 : (posPart ω).sum (fun _ w => w) = 0
  · have hp0 : posPart ω = 0 := eq_zero_of_sum_zero _ hpn hM0
    have hn0 : negPart ω = 0 := eq_zero_of_sum_zero _ hnn (hM ▸ hM0)
    refine ⟨0, fun p => le_rfl, ?_, ?_⟩
    · rw [hp0]
      exact Finsupp.mapDomain_zero
    · rw [hn0]
      exact Finsupp.mapDomain_zero
  · set M := (posPart ω).sum (fun _ w => w) with hMdef
    have hMnn : 0 ≤ M := Finset.sum_nonneg fun x _ => hpn x
    refine ⟨∑ x ∈ (posPart ω).support, ∑ y ∈ (negPart ω).support,
      Finsupp.single (x, y) (posPart ω x * negPart ω y / M), ?_, ?_, ?_⟩
    · intro p
      simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · exact div_nonneg (mul_nonneg (hpn x) (hnn y)) hMnn
      · exact le_rfl
    · have key : ∀ x, ∑ y ∈ (negPart ω).support, posPart ω x * negPart ω y / M = posPart ω x := by
        intro x
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have : ∑ y ∈ (negPart ω).support, negPart ω y = M := hM.symm
        rw [this]
        exact mul_div_cancel_right₀ _ hM0
      rw [Finsupp.mapDomain_finset_sum]
      simp only [Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single]
      simp only [← Finsupp.single_finset_sum, key]
      exact Finsupp.sum_single _
    · have key : ∀ y, ∑ x ∈ (posPart ω).support, posPart ω x * negPart ω y / M = negPart ω y := by
        intro y
        rw [← Finset.sum_div, ← Finset.sum_mul]
        have : ∑ x ∈ (posPart ω).support, posPart ω x = M := rfl
        rw [this]
        exact mul_div_cancel_left₀ _ hM0
      rw [Finsupp.mapDomain_finset_sum]
      simp only [Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single]
      rw [Finset.sum_comm]
      simp only [← Finsupp.single_finset_sum, key]
      exact Finsupp.sum_single _

theorem plan_bound (c : α → α → ℝ) (K : ℝ) (ω : α →₀ ℝ) (π : α × α →₀ ℝ) (hπ : IsPlan ω π)
    (f : α → ℝ) (hf : ∀ x y, |f x - f y| ≤ K * c x y) :
    |ω.sum (fun x w => w * f x)| ≤ K * planCost c π := by
  obtain ⟨hnn, h1, h2⟩ := hπ
  have hpos : (posPart ω).sum (fun x w => w * f x) = π.sum (fun p w => w * f p.1) := by
    rw [← h1]
    exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have hneg : (negPart ω).sum (fun x w => w * f x) = π.sum (fun p w => w * f p.2) := by
    rw [← h2]
    exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  rw [sum_split, hpos, hneg]
  simp only [Finsupp.sum, planCost, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hnn p)]
  calc π p * |f p.1 - f p.2| ≤ π p * (K * c p.1 p.2) :=
        mul_le_mul_of_nonneg_left (hf _ _) (hnn p)
    _ = K * (π p * c p.1 p.2) := by ring

theorem weak_duality (c : α → α → ℝ) (K : ℝ) (hK : 0 ≤ K) (ω : α →₀ ℝ)
    (h0 : ω.sum (fun _ w => w) = 0) (f : α → ℝ) (hf : ∀ x y, |f x - f y| ≤ K * c x y) :
    |ω.sum (fun x w => w * f x)| ≤ K * transportCost c ω := by
  obtain ⟨π0, hπ0⟩ := plan_exists ω h0
  have hne : {x | ∃ π, IsPlan ω π ∧ x = planCost c π}.Nonempty := ⟨_, π0, hπ0, rfl⟩
  rcases hK.eq_or_lt with rfl | hKpos
  · have := plan_bound c 0 ω π0 hπ0 f hf
    simpa using this
  · have h : |ω.sum (fun x w => w * f x)| / K ≤ transportCost c ω := by
      refine le_csInf hne ?_
      rintro _ ⟨π, hπ, rfl⟩
      rw [div_le_iff₀ hKpos, mul_comm]
      exact plan_bound c K ω π hπ f hf
    rwa [div_le_iff₀ hKpos, mul_comm] at h

theorem transportCost_zero (c : α → α → ℝ) (hc : ∀ x y, 0 ≤ c x y) :
    transportCost c (0 : α →₀ ℝ) = 0 := by
  refine IsLeast.csInf_eq ⟨⟨0, ⟨fun p => le_rfl, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp [posPart]
  · simp [negPart]
  · simp [planCost]
  · rintro _ ⟨π, ⟨hnn, _, _⟩, rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hnn p) (hc _ _)

end Plans

/-! ### The collapsed space -/

section Relative
variable {V : Type u} [MetricSpace V]

/-- The extension by zero of a function on `V` to the collapsed set. -/
def liftFun (N : Finset V) (f : V → ℝ) : Collapsed N → ℝ :=
  fun u => (u : Option {x : V // x ∉ N}).elim 0 (fun x => f x.1)

theorem liftFun_collapse (N : Finset V) (f : V → ℝ) (hfN : ∀ n ∈ N, f n = 0) (x : V) :
    liftFun N f (collapse N x) = f x := by
  by_cases hx : x ∈ N
  · simp [collapse, liftFun, hx, hfN x hx]
  · simp [collapse, liftFun, hx]

theorem collapsedDist_nonneg (N : Finset V) (u v : Collapsed N) : 0 ≤ collapsedDist N u v := by
  rcases u with _ | x <;> rcases v with _ | y <;>
    simp [collapsedDist, Metric.infDist_nonneg, add_nonneg, dist_nonneg]

theorem liftFun_lip (N : Finset V) (hN : N.Nonempty) (K : ℝ) (hK : 0 ≤ K) (f : V → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ K * dist x y) (hfN : ∀ n ∈ N, f n = 0) (u v : Collapsed N) :
    |liftFun N f u - liftFun N f v| ≤ K * collapsedDist N u v := by
  have hinf : ∀ x, |f x| ≤ K * Metric.infDist x (N : Set V) := by
    intro x
    obtain ⟨n0, hn0⟩ := hN
    rcases hK.eq_or_lt with rfl | hKpos
    · have := hf x n0
      rw [hfN n0 hn0] at this
      simpa using this
    · have h : |f x| / K ≤ Metric.infDist x (N : Set V) := by
        refine (Metric.le_infDist (Finset.coe_nonempty.2 ⟨n0, hn0⟩)).2 fun n hn => ?_
        rw [div_le_iff₀ hKpos, mul_comm]
        have := hf x n
        rw [hfN n (Finset.mem_coe.1 hn)] at this
        simpa using this
      rwa [div_le_iff₀ hKpos, mul_comm] at h
  rcases u with _ | x <;> rcases v with _ | y
  · simp [liftFun, collapsedDist]
  · simpa [liftFun, collapsedDist, abs_sub_comm] using hinf y.1
  · simpa [liftFun, collapsedDist] using hinf x.1
  · simp only [liftFun, collapsedDist, Option.elim]
    rw [mul_min_of_nonneg _ _ hK]
    refine le_min (hf _ _) ?_
    calc |f x.1 - f y.1| ≤ |f x.1| + |f y.1| := abs_sub _ _
      _ ≤ K * Metric.infDist x.1 (N : Set V) + K * Metric.infDist y.1 (N : Set V) :=
          add_le_add (hinf _) (hinf _)
      _ = K * (Metric.infDist x.1 (N : Set V) + Metric.infDist y.1 (N : Set V)) := by ring

/-- Weak duality for the relative transport norm: for a `K`-Lipschitz function that vanishes on `N`,
`|∫ f dν| ≤ K 𝒟_N(ν)`. -/
theorem relative_weak_duality (N : Finset V) (hN : N.Nonempty) (ν : V →₀ ℝ)
    (hν : ν.sum (fun _ w => w) = 0) (K : ℝ) (hK : 0 ≤ K) (f : V → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ K * dist x y) (hfN : ∀ n ∈ N, f n = 0) :
    |ν.sum (fun x w => w * f x)| ≤ K * relativeNorm N ν := by
  have h0 : (ν.mapDomain (collapse N)).sum (fun _ w => w) = 0 := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hν
  have := weak_duality (collapsedDist N) K hK (ν.mapDomain (collapse N)) h0 (liftFun N f)
    (liftFun_lip N hN K hK f hf hfN)
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at this
  have e : ν.sum (fun a m => m * liftFun N f (collapse N a)) = ν.sum (fun x w => w * f x) :=
    Finsupp.sum_congr fun x _ => by rw [liftFun_collapse N f hfN]
  rw [e] at this
  exact this

/-- Item 1 of Theorem 424. -/
theorem transport_estimate (N : Finset V) (ν : V →₀ ℝ) (hν : ν.sum (fun _ w => w) = 0)
    (L : NNReal) (g : V → ℝ) (hg : LipschitzWith L g) (t e : V → ℝ)
    (hge : ∀ n ∈ N, |g n - t n| ≤ e n) (σ : V →₀ ℝ) (hσN : (↑σ.support : Set V) ⊆ (N : Set V))
    (hσ : σ.sum (fun _ w => w) = 0) :
    |ν.sum (fun x w => w * g x) - σ.sum (fun x w => w * t x)| ≤
      L * transportNorm (ν - σ) + ∑ n ∈ N, |σ n| * e n := by
  have hsub : σ.support ⊆ N := fun x hx => Finset.mem_coe.1 (hσN hx)
  have h0 : (ν - σ).sum (fun _ w => w) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), hν, hσ, sub_zero]
  have h1 : |(ν - σ).sum (fun x w => w * g x)| ≤ L * transportNorm (ν - σ) :=
    weak_duality (fun x y => dist x y) L (NNReal.coe_nonneg L) (ν - σ) h0 g (fun x y => by
      have := hg.dist_le_mul x y
      rwa [Real.dist_eq] at this)
  have h2 : (ν - σ).sum (fun x w => w * g x) =
      ν.sum (fun x w => w * g x) - σ.sum (fun x w => w * g x) :=
    Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _
  have h3 : σ.sum (fun x w => w * g x) - σ.sum (fun x w => w * t x) =
      ∑ n ∈ N, σ n * (g n - t n) := by
    rw [Finsupp.sum_of_support_subset _ hsub (fun x w => w * g x) (fun _ _ => zero_mul _),
      Finsupp.sum_of_support_subset _ hsub (fun x w => w * t x) (fun _ _ => zero_mul _),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h4 : |∑ n ∈ N, σ n * (g n - t n)| ≤ ∑ n ∈ N, |σ n| * e n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hge n hn) (abs_nonneg _)
  have h5 : ν.sum (fun x w => w * g x) - σ.sum (fun x w => w * t x) =
      (ν - σ).sum (fun x w => w * g x) + ∑ n ∈ N, σ n * (g n - t n) := by
    rw [h2, ← h3]
    ring
  rw [h5]
  exact (abs_add _ _).trans (add_le_add h1 h4)

/-- Item 3 of Theorem 424. -/
theorem relativeNorm_eq_zero (N : Finset V) (hN : N.Nonempty) (ν : V →₀ ℝ)
    (hν : ν.sum (fun _ w => w) = 0) :
    relativeNorm N ν = 0 ↔ ∀ x, x ∉ N → ν x = 0 := by
  classical
  constructor
  · intro h0 x hx
    by_contra hνx
    let B : Finset V := N ∪ ν.support.erase x
    have hxB : x ∉ (B : Set V) := by
      simp only [B, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_erase, not_or]
      exact ⟨hx, fun h => h.1 rfl⟩
    have hBne : (B : Set V).Nonempty := by
      obtain ⟨n, hn⟩ := hN
      exact ⟨n, Finset.mem_coe.2 (Finset.mem_union_left _ hn)⟩
    have hr : 0 < Metric.infDist x (B : Set V) :=
      ((B.finite_toSet.isClosed).not_mem_iff_infDist_pos hBne).1 hxB
    set r := Metric.infDist x (B : Set V) with hrdef
    let f : V → ℝ := fun y => max 0 (r - dist y x)
    have hf1 : ∀ y z, |f y - f z| ≤ 1 * dist y z := by
      intro y z
      have h1 := abs_max_sub_max_le_abs (r - dist y x) (r - dist z x) 0
      have h2 : |(r - dist y x) - (r - dist z x)| ≤ dist y z := by
        rw [abs_le]
        constructor <;> linarith [dist_triangle y z x, dist_triangle z y x, dist_comm y z]
      simp only [f, one_mul]
      calc |max 0 (r - dist y x) - max 0 (r - dist z x)|
          = |max (r - dist y x) 0 - max (r - dist z x) 0| := by
            rw [max_comm 0, max_comm 0 (r - dist z x)]
        _ ≤ _ := h1.trans h2
    have hfB : ∀ y ∈ B, f y = 0 := by
      intro y hy
      have : r ≤ dist x y := Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 hy)
      simp only [f]
      rw [dist_comm] at this
      exact max_eq_left (by linarith)
    have hfN : ∀ n ∈ N, f n = 0 := fun n hn => hfB n (Finset.mem_union_left _ hn)
    have hd := relative_weak_duality N hN ν hν 1 zero_le_one f hf1 hfN
    rw [h0, mul_zero] at hd
    have hsum : ν.sum (fun y w => w * f y) = ν x * r := by
      have hx' : x ∈ ν.support := Finsupp.mem_support_iff.2 hνx
      rw [Finsupp.sum, Finset.sum_eq_single x]
      · have : f x = r := by simp [f, hr.le]
        rw [this]
      · intro y hy hyx
        rw [hfB y (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hyx, hy⟩)), mul_zero]
      · intro h
        exact absurd hx' h
    rw [hsum] at hd
    have := abs_nonpos_iff.1 hd
    rcases mul_eq_zero.1 this with h | h
    · exact hνx h
    · exact hr.ne' h
  · intro h
    have hω : ν.mapDomain (collapse N) = 0 := by
      have e : ν.sum (fun a m => Finsupp.single (collapse N a) m) =
          ν.sum (fun _ m => Finsupp.single (none : Collapsed N) m) := by
        refine Finsupp.sum_congr fun a ha => ?_
        have haN : a ∈ N := by
          by_contra hc
          exact (Finsupp.mem_support_iff.1 ha) (h a hc)
        simp [collapse, haN]
      rw [Finsupp.mapDomain, e]
      have : ν.sum (fun _ m => Finsupp.single (none : Collapsed N) m) =
          Finsupp.single none (ν.sum fun _ m => m) :=
        (Finsupp.single_finset_sum _ _ _).symm
      rw [this, hν, Finsupp.single_zero]
    unfold relativeNorm
    rw [hω]
    exact transportCost_zero _ (collapsedDist_nonneg N)

/-- Item 4 of Theorem 424, the bound. -/
theorem extension_gap_bound (N : Finset V) (hN : N.Nonempty) (ν : V →₀ ℝ)
    (hν : ν.sum (fun _ w => w) = 0) (L : NNReal) (g g₀ : V → ℝ) (hg : LipschitzWith L g)
    (hg₀ : LipschitzWith L g₀) (hgg : ∀ n ∈ N, g n = g₀ n) :
    |ν.sum (fun x w => w * (g x - g₀ x))| ≤ 2 * L * relativeNorm N ν := by
  have := relative_weak_duality N hN ν hν (2 * L) (by positivity) (fun x => g x - g₀ x)
    (fun x y => by
      have h1 := hg.dist_le_mul x y
      have h2 := hg₀.dist_le_mul x y
      rw [Real.dist_eq] at h1 h2
      calc |(g x - g₀ x) - (g y - g₀ y)| = |(g x - g y) - (g₀ x - g₀ y)| := by ring_nf
        _ ≤ |g x - g y| + |g₀ x - g₀ y| := abs_sub _ _
        _ ≤ 2 * L * dist x y := by linarith)
    (fun n hn => by simp [hgg n hn])
  exact this

/-- Item 4 of Theorem 424, the sharpness under the duality. -/
theorem extension_gap_sharp (N : Finset V) (ν : V →₀ ℝ) (hdual : RelativeDuality N ν)
    (L : NNReal) (c ε : ℝ) (hε : 0 < ε) :
    ∃ g g₀ : V → ℝ, LipschitzWith L g ∧ LipschitzWith L g₀ ∧ (∀ n ∈ N, g n = c ∧ g₀ n = c) ∧
      2 * L * relativeNorm N ν - ε ≤ |ν.sum (fun x w => w * (g x - g₀ x))| := by
  set S : Set ℝ := {x | ∃ f : V → ℝ, LipschitzWith 1 f ∧ (∀ n ∈ N, f n = 0) ∧
    x = |ν.sum fun v w => w * f v|} with hS
  have hne : S.Nonempty := 
    ⟨_, fun _ => 0, (LipschitzWith.const (0 : ℝ)).weaken (zero_le _), fun _ _ => rfl, rfl⟩
  have hδ : 0 < ε / (2 * L + 1) := by positivity
  have hlt : relativeNorm N ν - ε / (2 * L + 1) < sSup S := by
    unfold RelativeDuality at hdual
    rw [← hdual]
    linarith
  obtain ⟨_, ⟨f, hf1, hfN, rfl⟩, hfgt⟩ := exists_lt_of_lt_csSup hne hlt
  have hLip : ∀ s : ℝ, (s = 1 ∨ s = -1) → LipschitzWith L (fun x => c + s * L * f x) := by
    intro s hs
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hf1.dist_le_mul x y
    rw [Real.dist_eq] at h ⊢
    simp only [NNReal.coe_one, one_mul] at h
    have : c + s * L * f x - (c + s * L * f y) = s * L * (f x - f y) := by ring
    rw [this, abs_mul, abs_mul]
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [hs', one_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg L)
  refine ⟨fun x => c + 1 * L * f x, fun x => c + (-1) * L * f x, hLip 1 (Or.inl rfl),
    hLip (-1) (Or.inr rfl), fun n hn => ?_, ?_⟩
  · simp [hfN n hn]
  · have e : ν.sum (fun x w => w * ((c + 1 * L * f x) - (c + (-1) * L * f x))) =
        (2 * L) * ν.sum (fun x w => w * f x) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * L)]
    have h2L : 2 * (L : ℝ) * (ε / (2 * L + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [NNReal.coe_nonneg L]

/-- The soft threshold at level `e`: `u` minus its clamp to `[-e, e]`. -/
def softThreshold (e u : ℝ) : ℝ := u - max (-e) (min u e)

theorem softThreshold_lip (e : ℝ) (he : 0 ≤ e) (u v : ℝ) :
    |softThreshold e u - softThreshold e v| ≤ |u - v| := by
  unfold softThreshold
  rcases le_total u v with h | h
  · rw [abs_sub_comm u v, abs_of_nonneg (by linarith : 0 ≤ v - u), abs_le]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ u - v), abs_le]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem softThreshold_eq_zero (e u : ℝ) (h : |u| ≤ e) : softThreshold e u = 0 := by
  rw [abs_le] at h
  unfold softThreshold
  simp only [max_def, min_def]
  split_ifs <;> linarith [h.1, h.2]

theorem abs_clamp_le (e u : ℝ) (he : 0 ≤ e) : |max (-e) (min u e)| ≤ e := by
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Item 5 of Theorem 424. -/
theorem lipschitz_close (N : Finset V) (hN : N.Nonempty) (ν : V →₀ ℝ)
    (hν : ν.sum (fun _ w => w) = 0) (L L₀ : NNReal) (g g₀ : V → ℝ) (e : ℝ)
    (hg : LipschitzWith L g) (hg₀ : LipschitzWith L₀ g₀) (hge : ∀ n ∈ N, |g n - g₀ n| ≤ e) :
    |ν.sum (fun x w => w * (g x - g₀ x))| ≤
      (L + L₀) * relativeNorm N ν + e * totalVariation ν := by
  obtain ⟨n0, hn0⟩ := hN
  have he : 0 ≤ e := (abs_nonneg _).trans (hge n0 hn0)
  set h : V → ℝ := fun x => g x - g₀ x with hh
  have hlip : ∀ x y, |softThreshold e (h x) - softThreshold e (h y)| ≤ ((L : ℝ) + L₀) * dist x y := by
    intro x y
    refine (softThreshold_lip e he _ _).trans ?_
    have h1 := hg.dist_le_mul x y
    have h2 := hg₀.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2
    calc |h x - h y| = |(g x - g y) - (g₀ x - g₀ y)| := by simp only [hh]; ring_nf
      _ ≤ |g x - g y| + |g₀ x - g₀ y| := abs_sub _ _
      _ ≤ ((L : ℝ) + L₀) * dist x y := by
        linarith
  have hzero : ∀ n ∈ N, softThreshold e (h n) = 0 := fun n hn => softThreshold_eq_zero e _ (hge n hn)
  have hd := relative_weak_duality N ⟨n0, hn0⟩ ν hν ((L : ℝ) + L₀) (by positivity)
    (fun x => softThreshold e (h x)) hlip hzero
  have hsplit : ν.sum (fun x w => w * h x) =
      ν.sum (fun x w => w * softThreshold e (h x)) +
        ∑ x ∈ ν.support, ν x * max (-e) (min (h x) e) := by
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [softThreshold]
    ring
  have hcl : |∑ x ∈ ν.support, ν x * max (-e) (min (h x) e)| ≤ e * totalVariation ν := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold totalVariation
    rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, mul_comm e]
    exact mul_le_mul_of_nonneg_left (abs_clamp_le e _ he) (abs_nonneg _)
  show |ν.sum (fun x w => w * h x)| ≤ _
  rw [hsplit]
  exact (abs_add _ _).trans (add_le_add hd hcl)

end Relative

end

end LTIntRelease.LTInt.Ch4
