/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeDerivativeMargins

import LTIntRelease.Chapter06.Core.LegacyDensePortCover

import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open LTIntRelease.Literature.ModernCausal

open HeadKernel

open scoped BigOperators

noncomputable section

def learnedXi (j : ℕ) : ℝ := (j:ℝ)+1

theorem learned_xi_pos (j : ℕ) : 0<learnedXi j := by
  unfold learnedXi
  positivity

theorem learned_xi_injective (N : ℕ) :
    Function.Injective (fun j:Fin N=>learnedXi j.val) := by
  intro i j h
  apply Fin.ext
  change (i.val:ℝ) + 1 = (j.val:ℝ) + 1 at h
  exact_mod_cast add_right_cancel h

def learnedVandermonde (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (Matrix.vandermonde (fun j:Fin N=>learnedXi j.val))ᵀ

theorem learned_vandermonde_apply (N : ℕ) (h j : Fin N) :
    learnedVandermonde N h j=learnedXi j.val^h.val := rfl

theorem learned_vandermonde_det (N : ℕ) :
    (learnedVandermonde N).det≠0 := by
  unfold learnedVandermonde
  rw [Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (learned_xi_injective N)

theorem learned_vandermonde_inverse (N : ℕ) (x : Fin N→ℝ) :
    (learnedVandermonde N)⁻¹ *ᵥ (learnedVandermonde N *ᵥ x)=x := by
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (learned_vandermonde_det N)),
    Matrix.one_mulVec]

def learnedPrefixWeight (h j : ℕ) : ℝ := learnedXi j^h

def learnedPrefixDen (h i : ℕ) : ℝ := ∑ j∈Hardy.mask i,learnedPrefixWeight h j

theorem learned_prefix_den_pos (h i : ℕ) : 0<learnedPrefixDen h i := by
  unfold learnedPrefixDen
  have hi : i∈Hardy.mask i := by simp [Hardy.mask]
  exact (pow_pos (learned_xi_pos i) h).trans_le
    (Finset.single_le_sum (fun j _=>(pow_pos (learned_xi_pos j) h).le) hi)

def learnedPrefixAggregate (h i : ℕ) (s : ℕ→ℝ) : ℝ :=
  headCoord (Hardy.mask i) (fun j=>(h:ℝ)*Real.log (learnedXi j)) s

theorem learned_prefix_exp (h j : ℕ) :
    Real.exp ((h:ℝ)*Real.log (learnedXi j))=learnedPrefixWeight h j := by
  rw [← Real.log_pow,Real.exp_log (pow_pos (learned_xi_pos j) h)]
  rfl

theorem learned_prefix_aggregate_exact (h i : ℕ) (s : ℕ→ℝ) :
    learnedPrefixDen h i*learnedPrefixAggregate h i s=
      ∑ j∈Hardy.mask i,learnedPrefixWeight h j*s j := by
  unfold learnedPrefixAggregate headCoord
    LTIntRelease.Literature.CausalPrediction.Resources.scalarMean
  simp_rw [learned_prefix_exp]
  have hd := learned_prefix_den_pos h i
  change learnedPrefixDen h i*
    ((∑ j∈Hardy.mask i,learnedPrefixWeight h j*s j)/learnedPrefixDen h i)=_
  field_simp [hd.ne']

theorem learned_prefix_aggregate_bound (h i : ℕ) (s : ℕ→ℝ)
    (hs : ∀ j≤ i,|s j|≤1) :
    |learnedPrefixAggregate h i s|≤1 := by
  unfold learnedPrefixAggregate
  apply head_coord_bounded
  · rw [Hardy.card_mask]
    exact Hardy.N_pos i
  · intro j hj
    exact hs j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj)

def learnedMaskedSigns (N i : ℕ) (s : ℕ→ℝ) : Fin N→ℝ :=
  fun j=>if j.val≤ i then s j.val else 0

theorem learned_vandermonde_prefix_moment (N i : ℕ) (hi : i<N) (s : ℕ→ℝ)
    (h : Fin N) :
    (learnedVandermonde N *ᵥ learnedMaskedSigns N i s) h=
      learnedPrefixDen h.val i*learnedPrefixAggregate h.val i s := by
  rw [learned_prefix_aggregate_exact]
  unfold Matrix.mulVec dotProduct
  simp only [learned_vandermonde_apply,learnedMaskedSigns,learnedPrefixWeight,mul_ite,mul_zero]
  rw [← Finset.sum_filter]
  let e : Fin N↪ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : (univ.filter (fun j:Fin N=>j.val≤ i)).map e=Hardy.mask i := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa [Hardy.mask,e,Nat.lt_succ_iff] using ha
    · intro hj
      have hj' : j≤ i := by simpa [Hardy.mask,Nat.lt_succ_iff] using hj
      exact ⟨⟨j,hj'.trans_lt hi⟩,hj',rfl⟩
  rw [← he,Finset.sum_map]
  rfl

theorem learned_prefix_invert (N i : ℕ) (hi : i<N) (s : ℕ→ℝ) :
    (learnedVandermonde N)⁻¹ *ᵥ
      (fun h=>learnedPrefixDen h.val i*learnedPrefixAggregate h.val i s)=
      learnedMaskedSigns N i s := by
  have H : (fun h:Fin N=>learnedPrefixDen h.val i*learnedPrefixAggregate h.val i s)=
      learnedVandermonde N *ᵥ learnedMaskedSigns N i s := by
    funext h
    exact (learned_vandermonde_prefix_moment N i hi s h).symm
  rw [H,learned_vandermonde_inverse]

def learnedReluGate (x e : ℝ) : ℝ :=
  max 0 (x+e-1)-max 0 (-x+e-1)

theorem learned_relu_gate_one (x : ℝ) : learnedReluGate x 1=x := by
  unfold learnedReluGate
  ring_nf
  by_cases h : 0≤x
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring

theorem learned_relu_gate_zero (x : ℝ) (hx : |x|≤1) :
    learnedReluGate x 0=0 := by
  unfold learnedReluGate
  rw [max_eq_left (by linarith [(abs_le.mp hx).2]),
    max_eq_left (by linarith [(abs_le.mp hx).1])]
  ring

theorem learned_gate_den_exact (N i : ℕ) (hi : i<N) (h : Fin N)
    (a : ℝ) (ha : |a|≤1) :
    (∑ k:Fin N,learnedPrefixDen h.val k.val*
      learnedReluGate a (if k.val=i then 1 else 0))=
      learnedPrefixDen h.val i*a := by
  let j : Fin N := ⟨i,hi⟩
  rw [Finset.sum_eq_single j]
  · simp [j,learned_relu_gate_one]
  · intro k _ hk
    have hne : k.val≠i := fun H=>hk (Fin.ext H)
    rw [if_neg hne,learned_relu_gate_zero a ha,mul_zero]
  · simp

theorem learned_prefix_relu_inverse (N i : ℕ) (hi : i<N) (s : ℕ→ℝ)
    (hs : ∀ j≤ i,|s j|≤1) :
    (learnedVandermonde N)⁻¹ *ᵥ
      (fun h=>∑ k:Fin N,learnedPrefixDen h.val k.val*
        learnedReluGate (learnedPrefixAggregate h.val i s) (if k.val=i then 1 else 0))=
      learnedMaskedSigns N i s := by
  simp_rw [learned_gate_den_exact N i hi _
    (learnedPrefixAggregate _ i s) (learned_prefix_aggregate_bound _ i s hs)]
  exact learned_prefix_invert N i hi s

end

end LTIntRelease.LTInt.P05

