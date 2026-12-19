/- Shared formal support for the paper results.
Related numbered paper statements: 46. -/
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Instances.Matrix
import LTIntRelease.Support.LTabs.A09.Configurations

/-! Internal ablation rules.

A rule of ablations is internal when the symmetries of the mechanism carry it into itself up to
renaming. Then configuration observations and the minimal number of ablations do not depend on the
parameterization (`internal_obs`, `internal_minCard`). For a fixed family of projectors, a
preconnected set of symmetries through the identity that permutes the family by conjugation commutes
with each projector (`commute_of_preconnected`). Consequences: if all invertible matrices are
symmetries, the only fixed internal projectors are `0` and `1` (`value_ablation_trivial`); if all
positive diagonal matrices are symmetries, the fixed internal projectors are coordinate projectors
(`local_ablation_coordinates`). -/

namespace LTIntRelease.LTabs.A09
open Matrix Set

section Abstract
variable {G Θ X V W E : Type*} [Group G] [MulAction G Θ]

/-- **An internal rule of ablations**: the symmetries carry the rule into itself up to renaming. -/
def InternalRule (ρ : G → V ≃ V) (Q : Θ → Finset E → V → V) (π : G → E ≃ E) : Prop :=
  ∀ g θ S v, Q (g • θ) (S.map (π g).toEmbedding) (ρ g v) = ρ g (Q θ S v)

/-- **Configuration observations of an internal rule do not depend on the parameterization.** -/
theorem internal_obs (ρ : G → V ≃ V) (Q : Θ → Finset E → V → V) (π : G → E ≃ E)
    (hQ : InternalRule ρ Q π) (s : Θ → X → V) (hs : ∀ g θ x, s (g • θ) x = ρ g (s θ x))
    (M : Θ → X → V → W) (hM : ∀ g θ x v, M (g • θ) x (ρ g v) = M θ x v) (g : G) (θ : Θ)
    (S : Finset E) (x : X) :
    M (g • θ) x (Q (g • θ) (S.map (π g).toEmbedding) (s (g • θ) x)) =
      M θ x (Q θ S (s θ x)) := by
  rw [hs, hQ, hM]

/- Paper statement 46 (partial). -/
/-- The observation of every configuration of names on the input `x` at parameters `θ`. -/
def internalObs (Q : Θ → Finset E → V → V) (s : Θ → X → V) (M : Θ → X → V → W) (θ : Θ)
    (x : X) : ↥(Set.univ : Set (Finset E)) → W :=
  fun S => M θ x (Q θ S.1 (s θ x))

/-- **The minimal number of ablations of an internal rule is constant on orbits.** -/
theorem internal_minCard (ρ : G → V ≃ V) (Q : Θ → Finset E → V → V) (π : G → E ≃ E)
    (hQ : InternalRule ρ Q π) (s : Θ → X → V) (hs : ∀ g θ x, s (g • θ) x = ρ g (s θ x))
    (M : Θ → X → V → W) (hM : ∀ g θ x v, M (g • θ) x (ρ g v) = M θ x v) (R : W → Prop)
    (g : G) (θ : Θ) (x : X) :
    minCard Set.univ (internalObs Q s M (g • θ) x) R =
      minCard Set.univ (internalObs Q s M θ x) R := by
  apply minCard_transport (π g)
  intro S
  have key : M (g • θ) x (Q (g • θ) (configEquiv (π g) S) (s (g • θ) x)) =
      M θ x (Q θ S (s θ x)) :=
    internal_obs ρ Q π hQ s hs M hM g θ S x
  constructor
  · rintro ⟨_, hR⟩
    refine ⟨Set.mem_univ S, ?_⟩
    simp only [internalObs] at hR ⊢
    rw [key] at hR
    exact hR
  · rintro ⟨_, hR⟩
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [internalObs] at hR ⊢
    rw [key]
    exact hR

end Abstract

/-- A real idempotent is `0` or `1`. -/
theorem real_idem {c : ℝ} (h : c * c = c) : c = 0 ∨ c = 1 := by
  have h' : c * (c - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

section Fixed
variable {n E : Type*} [Fintype n] [DecidableEq n] [Fintype E]

/-- **Criterion for fixed rules.** A preconnected set of symmetries through the identity that
permutes a finite family of matrices by conjugation commutes with each member. -/
theorem commute_of_preconnected (P : E → Matrix n n ℝ) (S : Set (Matrix n n ℝ))
    (hS : IsPreconnected S) (h1 : (1 : Matrix n n ℝ) ∈ S) (hdet : ∀ g ∈ S, g.det ≠ 0)
    (hperm : ∀ g ∈ S, ∀ e, ∃ e', g * P e = P e' * g) (e : E) :
    ∀ g ∈ S, g * P e = P e * g := by
  set f : Matrix n n ℝ → Matrix n n ℝ := fun g => (g.det)⁻¹ • (g * P e * g.adjugate) with hfdef
  have hc : ContinuousOn f S := by
    refine ContinuousOn.smul ?_ ?_
    · exact continuousOn_inv₀.comp (continuous_id.matrix_det).continuousOn
        (fun g hg => hdet g hg)
    · exact ((continuous_id.matrix_mul continuous_const).matrix_mul
        continuous_id.matrix_adjugate).continuousOn
  have hinv : ∀ g : Matrix n n ℝ, g.det ≠ 0 → f g = g * P e * g⁻¹ := by
    intro g _
    rw [hfdef, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul]
  have hmaps : MapsTo f S (range P) := by
    intro g hg
    obtain ⟨e', he'⟩ := hperm g hg e
    refine ⟨e', ?_⟩
    have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr (hdet g hg)
    rw [hinv g (hdet g hg), he', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  intro g hg
  have hconst := hS.constant_of_mapsTo hc hmaps hg h1
  have h1det : (1 : Matrix n n ℝ).det ≠ 0 := by simp
  rw [hinv g (hdet g hg), hinv 1 h1det, inv_one, Matrix.one_mul, Matrix.mul_one] at hconst
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr (hdet g hg)
  calc g * P e = g * P e * g⁻¹ * g := by
        rw [Matrix.mul_assoc (g * P e), Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    _ = P e * g := by rw [hconst]

/-- An idempotent scalar matrix is `0` or `1`. -/
theorem scalar_idem {c : ℝ} (P : Matrix n n ℝ) [Nonempty n] (hP : P = Matrix.scalar n c)
    (hidem : P * P = P) : P = 0 ∨ P = 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have hc : c * c = c := by
    have := congrFun (congrFun hidem i) i
    rw [hP] at this
    simpa [Matrix.scalar_apply, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']
      using this
  rcases real_idem hc with h0 | h1
  · left
    rw [hP, h0]
    simp
  · right
    rw [hP, h1]
    simp

omit [Fintype n] in
/-- The transvection path from the identity. -/
theorem transvection_path_preconnected (i j : n) (c : ℝ) :
    IsPreconnected ((fun s : ℝ => Matrix.transvection i j (s * c)) '' Icc (0:ℝ) 1) := by
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  unfold Matrix.transvection
  refine continuous_const.add ?_
  refine continuous_pi (fun a => continuous_pi (fun b => ?_))
  simp only [Matrix.stdBasisMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_id.mul continuous_const
  · exact continuous_const

/-- **Values of a head, any operators**: a fixed finite family of matrices permuted by conjugation
with every invertible matrix consists of scalar matrices. -/
theorem value_ablation_scalar (P : E → Matrix n n ℝ)
    (hperm : ∀ g : Matrix n n ℝ, g.det ≠ 0 → ∀ e, ∃ e', g * P e = P e' * g) (e : E) :
    ∃ c : ℝ, Matrix.scalar n c = P e := by
  have hcomm : ∀ t : TransvectionStruct n ℝ, Commute t.toMatrix (P e) := by
    intro t
    set S := (fun s : ℝ => Matrix.transvection t.i t.j (s * t.c)) '' Icc (0:ℝ) 1 with hSdef
    have hdetS : ∀ g ∈ S, g.det ≠ 0 := by
      rintro _ ⟨s, -, rfl⟩
      rw [Matrix.det_transvection_of_ne _ _ t.hij]
      exact one_ne_zero
    have h1 : (1 : Matrix n n ℝ) ∈ S := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have ht : t.toMatrix ∈ S := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [TransvectionStruct.toMatrix]⟩
    exact commute_of_preconnected P S (transvection_path_preconnected t.i t.j t.c) h1 hdetS
      (fun g hg => hperm g (hdetS g hg)) e t.toMatrix ht
  exact Set.mem_range.mp (Matrix.mem_range_scalar_of_commute_transvectionStruct hcomm)

/-- **Values of a head**: a fixed family of idempotents permuted by conjugation with every invertible
matrix consists of `0` and `1`. -/
theorem value_ablation_trivial [Nonempty n] (P : E → Matrix n n ℝ)
    (hperm : ∀ g : Matrix n n ℝ, g.det ≠ 0 → ∀ e, ∃ e', g * P e = P e' * g)
    (hidem : ∀ e, P e * P e = P e) (e : E) : P e = 0 ∨ P e = 1 := by
  obtain ⟨c, hc⟩ := value_ablation_scalar P hperm e
  exact scalar_idem (P e) hc.symm (hidem e)

omit [Fintype n] in
/-- The diagonal path from the identity to a positive diagonal matrix. -/
theorem diagonal_path (d : n → ℝ) (hd : ∀ i, 0 < d i) :
    IsPreconnected ((fun s : ℝ => Matrix.diagonal (fun i => 1 + s * (d i - 1))) '' Icc (0:ℝ) 1) ∧
    ∀ g ∈ (fun s : ℝ => Matrix.diagonal (fun i => 1 + s * (d i - 1))) '' Icc (0:ℝ) 1,
      ∃ d' : n → ℝ, (∀ i, 0 < d' i) ∧ g = Matrix.diagonal d' := by
  refine ⟨isPreconnected_Icc.image _ (Continuous.continuousOn ?_), ?_⟩
  · refine continuous_pi (fun a => continuous_pi (fun b => ?_))
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact continuous_const
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨fun i => 1 + s * (d i - 1), fun i => ?_, rfl⟩
    show 0 < 1 + s * (d i - 1)
    rcases hs0.lt_or_eq with h | h
    · have := mul_pos h (hd i)
      nlinarith
    · rw [← h]
      norm_num

/-- A matrix commuting with every positive diagonal matrix is diagonal. -/
theorem diagonal_of_commute_pos (P : Matrix n n ℝ)
    (hcomm : ∀ d : n → ℝ, (∀ i, 0 < d i) → Matrix.diagonal d * P = P * Matrix.diagonal d) :
    ∀ i j, i ≠ j → P i j = 0 := by
  intro i j hij
  have h := congrFun (congrFun (hcomm (fun k => if k = i then 2 else 1)
    (fun k => by dsimp only; split_ifs <;> norm_num)) i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  rw [if_pos rfl, if_neg (Ne.symm hij)] at h
  linarith

/-- **Local mechanisms**: a fixed family of idempotents permuted by conjugation with every positive
diagonal matrix consists of diagonal matrices with entries `0` and `1` (coordinate projectors). -/
theorem local_ablation_coordinates (P : E → Matrix n n ℝ)
    (hperm : ∀ d : n → ℝ, (∀ i, 0 < d i) → ∀ e, ∃ e',
      Matrix.diagonal d * P e = P e' * Matrix.diagonal d)
    (hidem : ∀ e, P e * P e = P e) (e : E) :
    (∀ i j, i ≠ j → P e i j = 0) ∧ (∀ i, P e i i = 0 ∨ P e i i = 1) := by
  have hcomm : ∀ d : n → ℝ, (∀ i, 0 < d i) →
      Matrix.diagonal d * P e = P e * Matrix.diagonal d := by
    intro d hd
    obtain ⟨hS, hpos⟩ := diagonal_path d hd
    set S := (fun s : ℝ => Matrix.diagonal (fun i => 1 + s * (d i - 1))) '' Icc (0:ℝ) 1
    have hdetS : ∀ g ∈ S, g.det ≠ 0 := by
      intro g hg
      obtain ⟨d', hd', rfl⟩ := hpos g hg
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hd' i).ne')
    have h1 : (1 : Matrix n n ℝ) ∈ S := ⟨0, ⟨le_refl 0, zero_le_one⟩, by
      simp [Matrix.diagonal_one]⟩
    have hd1 : Matrix.diagonal d ∈ S := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
    refine commute_of_preconnected P S hS h1 hdetS (fun g hg e0 => ?_) e _ hd1
    obtain ⟨d', hd', rfl⟩ := hpos g hg
    exact hperm d' hd' e0
  have hoff := diagonal_of_commute_pos (P e) hcomm
  refine ⟨hoff, fun i => ?_⟩
  have h := congrFun (congrFun (hidem e) i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hji => by rw [hoff i j (Ne.symm hji),
    zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi)] at h
  exact real_idem h

end Fixed
end LTIntRelease.LTabs.A09
