/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Proposition 36. -/
import LTIntRelease.Support.LTabs.A08.Compatibility

namespace LTIntRelease.LTabs.A08
section General
variable {Q K S V A Z Y X U W : Type*}

def PairCompatible (b : Q → K → S) (L : Q ≃ Q) (R : K ≃ K) : Prop :=
  ∀ q k, b (L q) (R k) = b q k

theorem pair_trans (b : Q → K → S) (L L' : Q ≃ Q) (R R' : K ≃ K)
    (h : PairCompatible b L R) (h' : PairCompatible b L' R') :
    PairCompatible b (L.trans L') (R.trans R') := by
  intro q k
  change b (L' (L q)) (R' (R k)) = b q k
  rw [h', h]

theorem pair_inverse (b : Q → K → S) (L : Q ≃ Q) (R : K ≃ K)
    (h : PairCompatible b L R) : PairCompatible b L.symm R.symm := by
  intro q k
  simpa using (h (L.symm q) (R.symm k)).symm

theorem paired_observation (b : Q → K → S) (n : S → A) (L : Q ≃ Q) (R : K ≃ K)
    (h : PairCompatible b L R) (q : Q) (k : K) :
    n (b (L q) (R k)) = n (b q k) := congrArg n (h q k)

theorem aggregation_compensation (agg : A → V → Z) (out out' : Z → Y)
    (L : V ≃ V) (R : Z ≃ Z)
    (ha : ∀ a v, agg a (L v) = R (agg a v))
    (ho : ∀ z, out' (R z) = out z) (a : A) (v : V) :
    out' (agg a (L v)) = out (agg a v) := by rw [ha, ho]

theorem positioned_pair (b : Q → K → S) (pq : Q → Q) (pk : K → K)
    (L L' : Q ≃ Q) (R R' : K ≃ K)
    (hq : ∀ q, pq (L q) = L' (pq q)) (hk : ∀ k, pk (R k) = R' (pk k))
    (hb : PairCompatible b L' R') (q : Q) (k : K) :
    b (pq (L q)) (pk (R k)) = b (pq q) (pk k) := by rw [hq, hk, hb]

def Intertwines (φ : U → V) (L : U ≃ U) (R : V ≃ V) : Prop :=
  ∀ u, φ (L u) = R (φ u)

theorem intertwines_trans (φ : U → V) (L L' : U ≃ U) (R R' : V ≃ V)
    (h : Intertwines φ L R) (h' : Intertwines φ L' R') :
    Intertwines φ (L.trans L') (R.trans R') := by
  intro u
  change φ (L' (L u)) = R' (R (φ u))
  rw [h', h]

theorem intertwines_inverse (φ : U → V) (L : U ≃ U) (R : V ≃ V)
    (h : Intertwines φ L R) : Intertwines φ L.symm R.symm := by
  intro u
  apply R.injective
  simpa using (h (L.symm u)).symm

theorem nonlinear_compensation (φ : U → V) (inp : X → U) (out : V → Y)
    (L : U ≃ U) (R : V ≃ V) (h : Intertwines φ L R) (x : X) :
    out (R.symm (φ (L (inp x)))) = out (φ (inp x)) := by rw [h, Equiv.symm_apply_apply]

theorem nonlinear_compensation_iff (φ : U → V) (L : U ≃ U) (R : V ≃ V) :
    (∀ u : U, R.symm (φ (L u)) = φ u) ↔ Intertwines φ L R := by
  constructor
  · intro h u
    have e := congrArg R (h u)
    simpa using e
  · intro h u
    rw [h, Equiv.symm_apply_apply]

theorem gated_compensation (b : U → W → V) (out : V → Y)
    (L : U ≃ U) (M : W ≃ W) (R : V ≃ V)
    (h : ∀ u v, b (L u) (M v) = R (b u v)) (u : U) (v : W) :
    out (R.symm (b (L u) (M v))) = out (b u v) := by rw [h, Equiv.symm_apply_apply]

end General

section Permutations
variable {H J X Y : Type*}

theorem pointwise_permute (φ : X → Y) (π : H ≃ H) (x : H → X) :
    (fun i => φ (x (π i))) = (fun i => (φ ∘ x) (π i)) := rfl

def Shares (s : H → J) (π : H ≃ H) (τ : J ≃ J) : Prop :=
  ∀ i, s (π i) = τ (s i)

theorem shares_trans (s : H → J) (π π' : H ≃ H) (τ τ' : J ≃ J)
    (h : Shares s π τ) (h' : Shares s π' τ') :
    Shares s (π.trans π') (τ.trans τ') := by
  intro i
  change s (π' (π i)) = τ' (τ (s i))
  rw [h', h]

theorem shares_inverse (s : H → J) (π : H ≃ H) (τ : J ≃ J)
    (h : Shares s π τ) : Shares s π.symm τ.symm := by
  intro i
  apply τ.injective
  simpa using (h (π.symm i)).symm

theorem shared_value_compatible (s : H → J) (π : H ≃ H) (τ : J ≃ J)
    (h : Shares s π τ) (v : J → X) (i : H) :
    v (s (π i)) = v (τ (s i)) := congrArg v (h i)

end Permutations

section Linear
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem residual_add (C : E →ₗ[ℝ] F) (x y : E) :
    C (x+y) = C x + C y := map_add C x y

/- Paper: Proposition 36 "Residual addition" (Section 1.3). -/
theorem residual_add_iff (L R T : E →ₗ[ℝ] F) :
    (∀ x y, L x + R y = T (x+y)) ↔ L = T ∧ R = T := by
  constructor
  · intro h
    constructor
    · ext x
      simpa using h x 0
    · ext x
      simpa using h 0 x
  · rintro ⟨rfl, rfl⟩ x y
    exact (map_add _ x y).symm

theorem affine_pre (W : E →ₗ[ℝ] F) (b : F) (L : F ≃ₗ[ℝ] F) (x : E) :
    (L.toLinearMap.comp W) x + L b = L (W x+b) := by simp

theorem affine_post (W : E →ₗ[ℝ] F) (b : F) (R : E ≃ₗ[ℝ] E) (x : E) :
    (W.comp R.symm.toLinearMap) (R x) + b = W x + b := by simp

end Linear

section Gate
variable {H : Type*}
theorem gated_diagonal (u v d : H → ℝ) (hd : ∀ i, d i ≠ 0) :
    (fun i => (d i)⁻¹ * (u i * (d i * v i))) = (fun i => u i * v i) := by
  funext i
  field_simp [hd i]
  <;> ring
end Gate
end LTIntRelease.LTabs.A08
