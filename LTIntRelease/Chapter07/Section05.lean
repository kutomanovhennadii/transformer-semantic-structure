/- Chapter 7, Section 7.5 of the paper: "Sharpness of the bounds on an actual causal transformer". The statements in
the order of the paper. -/
import LTIntRelease.Chapter07.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section

/-! ### Theorem 725. Sharpness of the bounds of the local cost -/

/-- Theorem 725 (Sharpness of the bounds of the local cost).

`omitted g` is the set of the indices `j` whose port `b_j` is left to the recipient. The first part says that the
profile satisfies the conditions of Section 7.4. In item 6 the two readers coincide on every input whose
nonmatching copies lie in at most `r` atoms. -/
theorem sharpness_of_local_cost_bounds {m : ℕ} (hm : 2 ≤ m) :
    (∀ K : Set (Finset (Fin m)), IsCopyFamily K →
      WorkingSetup (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) ∧
      -- 1. the natural rows
      (∀ t : Fin m → Bool, signReader K () (duplicate t) = some (signProduct t)) ∧
      -- 2. the atoms
      atoms (layers (signProfile (Fin m))) = univ.image (fun j => {(j, false), (j, true)}) ∧
      -- 3. the working groups
      (∀ g, Works (signReader K) (signProfile (Fin m)).rows (signPairs (Fin m)) g ↔
        (∀ j, (j, false) ∈ g) ∧ omitted g ∈ K) ∧
      -- 4. the local cost and the exact minimum
      (∀ A ∈ atoms (layers (signProfile (Fin m))),
        localCost (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) A = 1) ∧
      ∃ D ∈ K, (∀ E ∈ K, E.card ≤ D.card) ∧
        leastWork (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) = 2 * m - D.card) ∧
    -- 5. both bounds of Corollary 719 are attained
    (∃ K : Set (Finset (Fin m)), IsCopyFamily K ∧
      leastWork (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) =
        ∑ A ∈ atoms (layers (signProfile (Fin m))),
          localCost (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) A) ∧
    (∃ K : Set (Finset (Fin m)), IsCopyFamily K ∧
      leastWork (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) =
        Fintype.card (Fin m × Bool) - (atoms (layers (signProfile (Fin m)))).sup fun A =>
          A.card - localCost (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) A) ∧
    -- 6. readers indistinguishable on at most `r` nonmatching atoms
    ∀ r, 1 ≤ r → r < m → ∃ K K' : Set (Finset (Fin m)), IsCopyFamily K ∧ IsCopyFamily K' ∧
      (∀ z : Fin m × Bool → Bool, (mismatches z).card ≤ r → signReader K () z = signReader K' () z) ∧
      leastWork (signProfile (Fin m)) (signReader K) (signPairs (Fin m)) = m ∧
      leastWork (signProfile (Fin m)) (signReader K') (signPairs (Fin m)) = 2 * m - r := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hall : leastWork (signProfile (Fin m)) (signReader Set.univ) (signPairs (Fin m)) = m := by
    rw [sign_leastWork all_isCopyFamily (D := univ) trivial fun E _ => card_le_univ E, card_univ, Fintype.card_fin]
    omega
  have hsmall : ∀ r, 1 ≤ r → r < m → leastWork (signProfile (Fin m))
      (signReader {D : Finset (Fin m) | D.card ≤ r}) (signPairs (Fin m)) = 2 * m - r := fun r hr hrm => by
    obtain ⟨D, _, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := r)
      (by rw [card_univ, Fintype.card_fin]; exact hrm.le)
    rw [sign_leastWork (small_isCopyFamily hr) (D := D) hD.le fun E hE => (show E.card ≤ r from hE).trans hD.ge,
      hD, Fintype.card_fin]
  refine ⟨fun K hK => ⟨sign_setup hK, signReader_natural hK, sign_atoms, sign_works_iff hK, fun A hA => ?_, ?_⟩,
    ⟨Set.univ, all_isCopyFamily, ?_⟩, ⟨{D | D.card ≤ 1}, small_isCopyFamily le_rfl, ?_⟩, fun r hr hrm =>
    ⟨Set.univ, {D | D.card ≤ r}, all_isCopyFamily, small_isCopyFamily hr, fun z hz => ?_, hall, hsmall r hr hrm⟩⟩
  · rw [sign_atoms] at hA
    obtain ⟨j, _, rfl⟩ := mem_image.1 hA
    exact sign_localCost hK j
  · obtain ⟨D, hD, hmax, _⟩ := duplicate_min_exact K hK.hereditary hK.empty_mem hK.singleton_mem
    refine ⟨D, hD, hmax, ?_⟩
    rw [sign_leastWork hK hD hmax, Fintype.card_fin]
  · rw [hall, (sign_bounds all_isCopyFamily).1, Fintype.card_fin]
  · rw [hsmall 1 le_rfl (by omega), (sign_bounds (small_isCopyFamily le_rfl)).2, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  · exact congrArg some (duplicate_read_equal_on_skeleton _ _ r (fun D hD => ⟨fun _ => hD, fun _ => trivial⟩) z hz)

/-! ### Theorem 727. Realization of prescribed compatibilities by a causal block -/

open LTIntRelease.Literature.ModernCausal LocalMaps DenseHeads DenseDecoder in
/-- Theorem 727 (Realization of prescribed compatibilities by a causal block).

The model `M` has one block with `2m` heads of width one, hidden state of width `2m` and identity normalizations;
its feed-forward part is an affine map of ReLUs of affine functions, one for each of the `2^(2m)` sign tuples. The
port `e c` is the output of the head `c`: it writes the sign of its role to its own coordinate `c` only. The last
two parts are the natural table (the logit of `true` minus the logit of `false` is `s(t)`) and the mixed table: the
actual rest of the block reads the outputs of the heads taken from the donor `a` on the group `g` and from the
recipient `v` outside it. -/
theorem realization_by_a_causal_block {m : ℕ} (hm : 2 ≤ m) (K : Set (Finset (Fin m))) (hK : IsCopyFamily K) :
    ∃ (e : Fin (2 * m) ≃ Fin m × Bool) (c₀ : Fin (2 * m)) (heads : Fin (2 * m) → Head (2 * m))
      (ff : LocalMap (Fin (2 * m)) (Fin (2 * m))) (M : Model (Option (Fin m × Bool)) Bool (2 * m)),
      M.depth = 1 ∧
      (∀ l, M.blocks l = ⟨2 * m, heads, identity, 0, identity, identity, ff, identity⟩) ∧
      (∀ c, (heads c).qdim = 1 ∧ (heads c).vdim = 1) ∧
      (∃ (w : (Fin (2 * m) → Bool) → Fin (2 * m) → ℝ) (β : ℝ) (u : Fin (2 * m) → (Fin (2 * m) → Bool) → ℝ),
        Fintype.card (Fin (2 * m) → Bool) = 2 ^ (2 * m) ∧
        ∀ x c, evalMap ff x c = ∑ i, u c i * max 0 (β + ∑ j, w i j * x j)) ∧
      (∀ t c k, headEval (heads c) (input M (signTokens t)) m k = if k = c then signVal (t (e c).1) else 0) ∧
      (∀ t, logits M (signTokens t) m true - logits M (signTokens t) m false = signProduct t) ∧
      ∀ (g : Finset (Fin m × Bool)) (a v : Fin m → Bool),
        evalMap (postMap (⟨2 * m, heads, identity, 0, identity, identity, ff, identity⟩ : Block (2 * m)))
          (input M (signTokens v) m + fun k => ∑ c, if e c ∈ g then headEval (heads c) (input M (signTokens a)) m k
            else headEval (heads c) (input M (signTokens v)) m k) c₀ =
          duplicateReader K (mix g (duplicate a) (duplicate v)) := by
  classical
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card (Fin m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  obtain ⟨e⟩ : Nonempty (Fin (2 * m) ≃ Fin m × Bool) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨c₀⟩ : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hin : ∀ t, input (physicalModel e c₀ K) (signTokens t) = signInput e t := fun t => by
    funext i j
    simp [input, physicalModel, signInput]
  refine ⟨e, c₀, duplicateHead e, signedFF c₀ (physicalReader e K), physicalModel e c₀ K, rfl, fun _ => rfl,
    fun _ => ⟨rfl, rfl⟩, ⟨fun i j => signVal (i j), 1 - (Fintype.card (Fin (2 * m)) : ℝ),
      fun c i => if c = c₀ then physicalReader e K i - signVal (i c₀) else 0, ?_, fun x c => ?_⟩, fun t c k => ?_,
    fun t => ?_, fun g a v => ?_⟩
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · by_cases hc : c = c₀
    · simp only [evalMap, signedFF, if_pos hc]
      rfl
    · simp only [evalMap, signedFF, if_neg hc, zero_mul, sum_const_zero]
      rfl
  · rw [hin, duplicate_head_output]
  · have h := physical_natural_logits e c₀ K hK.empty_mem t
    rw [h.1, h.2, sub_zero]
  · rw [hin, hin]
    have h := physical_mixed_reader_exact e c₀ K (univ.filter fun c => e c ∈ g) a v
    have h1 : mixedHeads e (univ.filter fun c => e c ∈ g) a v = fun k => ∑ c,
        if e c ∈ g then headEval (duplicateHead e c) (signInput e a) m k
        else headEval (duplicateHead e c) (signInput e v) m k := funext fun k => by
      unfold mixedHeads
      exact sum_congr rfl fun c _ => by simp only [mem_filter, mem_univ, true_and]
    rw [h1] at h
    refine h.trans ?_
    unfold physicalReader
    refine congrArg (duplicateReader K) (funext fun j => ?_)
    simp only [P06.mix, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] <;> rfl

end
end LTIntRelease.LTInt.Ch7
