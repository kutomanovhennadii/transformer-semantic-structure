/- Auxiliary lemmas for the statements 623-627 of Section 6.6. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section05
import LTIntRelease.Chapter06.Section06.Definitions

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

theorem natural_response {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵] {E : Type*} (cont : C → 𝒵 → E)
    (Z : X → 𝒵) : D.natural (D.response cont Z) = fun x c => cont c (Z x) := by
  funext x c
  show cont c (D.substituted Z (some (D.S x)) x) = _
  rw [D.substituted_natural]

theorem Q_add_tables {E : Type*} [AddCommGroup E] [Module ℝ E] (Z Z' : X → C → E) :
    D.Q (Z + Z') = D.Q Z + D.Q Z' := D.project_add .Q Z Z'

theorem Q_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (Z Z' : X → C → E) :
    D.Q (Z - Z') = D.Q Z - D.Q Z' := D.project_sub .Q Z Z'

/-- The mean of an affine combination. -/
theorem mean_affine {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (s : Finset ι) {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] (b : E) (L : ∀ i, F i →ₗ[ℝ] E)
    (g : ∀ i, X → F i) :
    D.mean (fun x => b + ∑ i ∈ s, L i (g i x)) = b + ∑ i ∈ s, L i (D.mean (g i)) := by
  unfold mean
  simp only [smul_add, sum_add_distrib, ← sum_smul, D.μ_sum, one_smul, smul_sum, map_sum, map_smul]
  rw [sum_comm]

section Accuracy
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Option S₀ → X → C → E) {κ : ℝ}

theorem kappa_nonneg (h : D.rhoMax W ≤ κ) : 0 ≤ κ :=
  (D.rho_nonneg W none).trans ((D.rho_le_max W none).trans h)

theorem rho_sq_le (h : D.rhoMax W ≤ κ) (t : Option S₀) : D.rho W t ^ 2 ≤ κ ^ 2 :=
  pow_le_pow_left₀ (D.rho_nonneg W t) ((D.rho_le_max W t).trans h) 2

theorem rhoBar_le (h : D.rhoMax W ≤ κ) : D.rhoBar W ≤ κ := by
  refine price_le_of_sq_le (D.kappa_nonneg W h) ?_
  unfold rhoBar
  rw [Real.sq_sqrt (sum_nonneg fun s _ => mul_nonneg (D.mass_pos s).le (sq_nonneg _))]
  calc ∑ s, D.mass s * D.rho W (some s) ^ 2 ≤ ∑ s, D.mass s * κ ^ 2 :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (D.rho_sq_le W h _) (D.mass_pos s).le
    _ = κ ^ 2 := by rw [← sum_mul, D.mass_sum, one_mul]

theorem rhoHat_le (h : D.rhoMax W ≤ κ) :
    D.rhoHat W ≤ Real.sqrt ((Fintype.card S₀ : ℝ) - 1) * κ := by
  have hc : (0 : ℝ) ≤ (Fintype.card S₀ : ℝ) - 1 := by
    have h1 : (2 : ℝ) ≤ Fintype.card S₀ := by exact_mod_cast D.two
    linarith
  refine price_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) (D.kappa_nonneg W h)) ?_
  unfold rhoHat
  rw [mul_pow, Real.sq_sqrt hc,
    Real.sq_sqrt (sum_nonneg fun s _ => mul_nonneg (sub_nonneg.2 (D.mass_le_one s)) (sq_nonneg _))]
  calc ∑ s, (1 - D.mass s) * D.rho W (some s) ^ 2 ≤ ∑ s, (1 - D.mass s) * κ ^ 2 :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (D.rho_sq_le W h _) (sub_nonneg.2 (D.mass_le_one s))
    _ = _ := by
        rw [← sum_mul, sum_sub_distrib, D.mass_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]

end Accuracy
end Contrasts

namespace EarlyBoundary
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] {D : Contrasts X C S₀}
  {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {G : EventGraph n V} (B : EarlyBoundary D G)

/-- The response of an initial port to the record does not connect the record with the context. -/
theorem value_initial {k : Fin n} (hk : k ∈ G.initial) : D.Q (D.valueTable (B.portResponse k)) = 0 := by
  have h1 : ∀ t x c, B.portResponse k t x c = B.input (D.substituted B.state t x) c k :=
    fun t x c => G.eval_initial _ hk
  by_cases hp : k ∈ B.ports
  · have h2 : D.valueTable (B.portResponse k) =
        fun x _ => D.mean fun y => D.substituted B.state (some (D.S x)) y k := by
      funext x c
      show D.mean (fun y => B.portResponse k (some (D.S x)) y c) = _
      congr 1
      funext y
      rw [h1]
      exact if_pos hp
    rw [h2]
    exact D.Q_prefix _
  · have h2 : D.valueTable (B.portResponse k) = fun _ c => B.context c k := by
      funext x c
      show D.mean (fun y => B.portResponse k (some (D.S x)) y c) = _
      have h3 : (fun y => B.portResponse k (some (D.S x)) y c) = fun _ => B.context c k := by
        funext y
        rw [h1]
        exact if_neg hp
      rw [h3]
      exact D.mean_const _
    rw [h2]
    exact D.Q_context _

/-- An event that is affine on the mixed states does not connect the record with the context first. -/
theorem value_affine {e : Fin n} (hin : ∀ j ∈ G.parents e, D.Q (D.valueTable (B.portResponse j)) = 0)
    (ha : G.AffineEvent (fun k (p : S₀ × X × C) => B.portResponse k (some p.1) p.2.1 p.2.2) e) :
    D.Q (D.valueTable (B.portResponse e)) = 0 := by
  obtain ⟨b, L, h⟩ := ha
  refine D.project_affine .Q (G.parents e) b L (fun j => D.valueTable (B.portResponse j)) hin fun x c => ?_
  show D.mean (fun y => B.portResponse e (some (D.S x)) y c) = _
  have h1 : (fun y => B.portResponse e (some (D.S x)) y c) =
      fun y => b + ∑ j ∈ G.parents e, L j (B.portResponse j (some (D.S x)) y c) :=
    funext fun y => h (D.S x, y, c)
  rw [h1]
  exact D.mean_affine (G.parents e) b L fun j y => B.portResponse j (some (D.S x)) y c

/-- The squared size of the response of a group is the sum over its ports. -/
theorem group_value_size (O : Finset (Fin n)) : D.valueSize (B.groupResponse O) ^ 2 =
    ∑ k : O, D.tnorm (D.Q (D.valueTable (B.portResponse k))) ^ 2 := by
  have h1 := D.group_size (V := fun k : O => V k) (D.valueTable (B.groupResponse O))
  refine h1.trans (sum_congr rfl fun k _ => ?_)
  have h2 : (fun x c => D.valueTable (B.groupResponse O) x c k) = D.valueTable (B.portResponse k) := by
    funext x c
    show groupCoord (V := fun k : O => V k) k (D.mean fun y => B.groupResponse O (some (D.S x)) y c) = _
    simp only [Contrasts.mean, map_sum, map_smul]
    rfl
  rw [h2]

theorem exists_first_connection (O : Finset (Fin n)) (h : 0 < D.valueSize (B.groupResponse O)) :
    ∃ e, B.FirstConnection O e := by
  classical
  obtain ⟨o, hoO, ho⟩ : ∃ o ∈ O, D.Q (D.valueTable (B.portResponse o)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := B.group_value_size O
    rw [sum_eq_zero fun k _ => by rw [hcon k k.2, D.tnorm_zero, zero_pow two_ne_zero]] at h1
    exact h.ne' (pow_eq_zero_iff two_ne_zero |>.1 h1)
  obtain ⟨e, he, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n))
    {k | D.Q (D.valueTable (B.portResponse k)) ≠ 0} ⟨o, ho⟩
  have hfirst : ∀ j < e, D.Q (D.valueTable (B.portResponse j)) = 0 := by
    intro j hj
    by_contra hne
    exact hmin j hne hj
  refine ⟨e, ⟨fun hi => he (B.value_initial hi), ⟨o, hoO, not_lt.1 (hmin o ho)⟩, he, hfirst, ?_, fun ha => ?_⟩⟩
  · by_contra hno
    exact he ((bypass B).1 e hno).2
  · exact he (B.value_affine (fun j hj => hfirst j (G.parents_lt e j hj)) ha)

theorem reads (e : Fin n) (he : e ∉ G.initial)
    (hin : ∀ j ∈ G.parents e, D.Q (fun x c => B.continuation j c (B.state x)) = 0)
    (ha : 0 < D.size (B.portResponse e))
    (h0 : D.rho (B.portResponse e) none < D.size (B.portResponse e))
    (h1 : D.rhoHat (B.portResponse e) < D.size (B.portResponse e)) : B.Reads e := by
  have hnat : D.natural (B.portResponse e) = fun x c => B.continuation e c (B.state x) :=
    D.natural_response _ _
  have hval := D.value_participation (B.portResponse e) ha
  refine ⟨?_, ?_, ?_, D.participation_ge _ ha, sub_pos.2 h0, D.natural_sub_value _, hval.2, sub_pos.2 h1⟩
  · rintro ⟨b, L, h⟩
    have h2 : D.Q (D.natural (B.portResponse e)) = 0 := by
      rw [hnat]
      exact D.project_affine .Q (G.parents e) b L (fun j x c => B.continuation j c (B.state x)) hin
        fun x c => h (x, c)
    unfold Contrasts.size at ha
    rw [h2, D.tnorm_zero] at ha
    exact lt_irrefl _ ha
  · by_contra hno
    have h2 := ((bypass B).1 e hno).1 none
    have h3 : D.size (B.portResponse e) =
        D.tnorm (D.Q fun x c => B.continuation e c (B.state x)) := by
      unfold Contrasts.size
      rw [hnat]
    rw [h3, ← h2] at h0
    exact lt_irrefl _ h0
  · by_contra hcon
    push_neg at hcon
    obtain ⟨x₀⟩ : Nonempty X := not_isEmpty_iff.1 fun hX => by
      have h2 := D.μ_sum
      rw [sum_of_isEmpty] at h2
      exact zero_ne_one h2
    have h2 : ∀ (x : X) (c : C) (t t' : S₀),
        B.portResponse e (some t) x c = B.portResponse e (some t') x c := by
      intro x c t t'
      show G.eval _ e = G.eval _ e
      rw [G.eval_event _ he, G.eval_event _ he]
      exact G.op_local e _ _ fun j hj => hcon j hj x c t t'
    have h3 : D.valueTable (B.portResponse e) = fun _ c => D.valueResponse (B.portResponse e) (some (D.S x₀)) c := by
      funext x c
      show D.mean (fun y => B.portResponse e (some (D.S x)) y c) =
        D.mean fun y => B.portResponse e (some (D.S x₀)) y c
      congr 1
      funext y
      exact h2 y c _ _
    have h4 : D.valueSize (B.portResponse e) = 0 := by
      unfold Contrasts.valueSize
      rw [h3, D.Q_context, D.tnorm_zero]
    linarith [hval.1, hval.2]

end EarlyBoundary

end
end LTIntRelease.LTInt.Ch6
