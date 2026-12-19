/- Formation and reuse of semantic structures.
Related numbered paper statements: 385, 463, 464. -/
import LTIntRelease.Chapter06.Core.LegacyPrefixCode

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {n l d r : ℕ}

def semanticThird (eps : ℝ) (he : 0 < eps)
    (w b : Fin d) (i : ℕ) (x : State d) : V d :=
  x i + semanticScalarIn b (semanticMean i
    (fun j => semanticScalarOut w (semanticNorm eps he (x j))))

/- Paper statement 385 (partial). -/
theorem semantic_second_third (a w b : Fin d) (eps : ℝ) (he : 0 < eps)
    (x : Fin l → V d) (hx : Function.Injective x)
    (ha : ∀ j, x j a = 1) (hw : ∀ j, x j w = 0) (hb : ∀ j, x j b = 0)
    (haw : a ≠ w) (hab : a ≠ b) (hbw : b ≠ w)
    (i : Fin n → ℕ) (u : Fin n → ℕ → Fin l)
    (hs : ∀ p p', (∀ v, (∃ j ≤ i p, u p j = v) ↔ (∃ j ≤ i p', u p' j = v)) → p = p') :
    ∃ (F : LocalMap (Fin d) (Fin d)) (c : V l),
      semanticGated a l F ∧
      (∀ j, semanticNorm eps he (semanticUpdate eps he F (x j)) w = c j) ∧
      let z := fun p => semanticThird eps he w b (i p)
        (fun j => semanticUpdate eps he F (x (u p j)))
      Function.Injective (fun p => z p b) ∧ (∀ p, z p a = 1) ∧
      (∀ k, k ≠ w → k ≠ b → ∀ p, z p k = x (u p (i p)) k) := by
  obtain ⟨c,hc⟩ := semantic_separating_mean i u hs
  obtain ⟨s,F,hsp,hF,h⟩ := semantic_fresh_table a eps he x
    (fun j => Pi.single w (c j)) ha (fun j k h => by rw [hx h]) (by
      intro j k h
      by_cases hkw : k = w
      · exact hkw.symm ▸ hw j
      · simp [Pi.single_apply,hkw] at h)
  have hv : ∀ j, semanticNorm eps he (semanticUpdate eps he F (x j)) w = s*c j :=
    fun j => by simpa using (h j w).2 (hw j)
  refine ⟨F,s • c,by simpa using hF,hv,?_⟩
  intro z
  have keep : ∀ k, k ≠ w → k ≠ b → ∀ p, z p k = x (u p (i p)) k := by
    intro k hkw hkb p
    have H := (h (u p (i p)) k).1 (by simp [Pi.single_apply,hkw])
    simp only [z,semanticThird,semantic_scalar_insert,Pi.add_apply,H,Pi.single_apply,
      if_neg hkb,add_zero]
  have hval : ∀ p, z p b =
      s * ∑ j ∈ Hardy.mask (i p), 1/Hardy.N (i p) * c (u p j) := by
    intro p
    have H := (h (u p (i p)) b).1 (by simp [Pi.single_apply,hbw])
    simp only [z,semanticThird,semantic_scalar_insert,Pi.add_apply,H,hb,zero_add,
      Pi.single_eq_same,semanticMean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ * semanticNorm eps he (semanticUpdate eps he F (x (u p j))) w = _
    rw [hv]
    ring
  refine ⟨fun p p' hz => ?_,fun p => (keep a haw hab p).trans (ha _),keep⟩
  apply hc
  apply mul_left_cancel₀ hsp.ne'
  exact (hval p).symm.trans (hz.trans (hval p'))

/- Paper statement 464 (partial). -/
theorem semantic_vector_register {S : Type} [Fintype S]
    (a : Fin d) (b : Fin r ↪ Fin d) (eps : ℝ) (he : 0 < eps)
    (x : S → V d) (Y : S → V r) (ha : ∀ j, x j a = 1)
    (hb : ∀ j k, x j (b k) = 0) (hc : ∀ i j, x i = x j → Y i = Y j) :
    ∃ s : ℝ, ∃ F, 0 < s ∧ semanticGated a (Fintype.card S) F ∧
      (∀ j, semanticSelect b (semanticNorm eps he (semanticUpdate eps he F (x j))) =
        s • Y j) ∧
      (∀ j c, (∀ k, c ≠ b k) → semanticUpdate eps he F (x j) c = x j c) := by
  obtain ⟨s,F,hs,hF,h⟩ := semantic_fresh_table a eps he x
    (fun j => semanticInsert b (Y j)) ha (fun i j h => congrArg (semanticInsert b) (hc i j h)) (by
      intro i c hn
      apply Classical.byContradiction
      intro hnz
      exact hn (semantic_insert_off b (Y i) c (fun k h => hnz (h.symm ▸ hb i k))))
  refine ⟨s,F,hs,hF,fun j => ?_,fun j c hf => (h j c).1 (semantic_insert_off b _ _ hf)⟩
  funext k
  have H := (h j (b k)).2 (hb j k)
  rw [semantic_read_insert] at H
  exact H

/- Paper statements 385 (partial), 463 (partial). -/
theorem semantic_fourth (a b : Fin d) (mark : Fin r ↪ Fin d)
    (eps : ℝ) (he : 0 < eps) (x : Fin n → V d) (Y : Fin n → V r)
    (ha : ∀ j, x j a = 1) (hm : ∀ j k, x j (mark k) = 0)
    (hx : Function.Injective x) (hsep : Function.Injective (fun j => x j b))
    (hb : ∀ k, b ≠ mark k) :
    ∃ s : ℝ, ∃ F, 0 < s ∧ semanticGated a n F ∧
      let z := fun j => semanticUpdate eps he F (x j)
      (∀ j, semanticSelect mark (semanticNorm eps he (z j)) = s • Y j) ∧
      Function.Injective (fun j => z j b) ∧
      (∀ j c, (∀ k, c ≠ mark k) → z j c = x j c) := by
  obtain ⟨s,F,hs,hF,hv,hk⟩ := semantic_vector_register a mark eps he x Y ha hm
    (fun i j h => by rw [hx h])
  refine ⟨s,F,hs,by simpa using hF,hv,?_,hk⟩
  intro i j hij
  exact hsep ((hk i b hb).symm.trans (hij.trans (hk j b hb)))

end

end LTIntRelease.LTInt.P05

