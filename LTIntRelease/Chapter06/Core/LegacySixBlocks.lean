/- Formation and reuse of semantic structures.
Related numbered paper statements: 385, 463, 464. -/
import LTIntRelease.Chapter06.Core.LegacyFullLiveCut

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {d r o l n : ℕ} {D : Type} [Fintype D]

/- Paper statements 385 (partial), 463 (partial), 464 (partial). -/
theorem semantic_six_blocks
    (a w b : Fin d) (mark out : Fin r ↪ Fin d) (report : Fin o ↪ Fin d)
    (eps : ℝ) (he : 0 < eps) (x : Fin l → V d)
    (hx : Function.Injective x) (ha : ∀ j, x j a = 1)
    (hw : ∀ j, x j w = 0) (hb : ∀ j, x j b = 0)
    (haw : a ≠ w) (hab : a ≠ b) (hbw : b ≠ w)
    (hm : ∀ k, (∀ j, x j (mark k) = 0) ∧ mark k ≠ w ∧ mark k ≠ b ∧ mark k ≠ a)
    (hout : ∀ k, a ≠ out k ∧ b ≠ out k)
    (hr : ∀ k, (∀ j, x j (report k) = 0) ∧ report k ≠ w ∧ report k ≠ b ∧
      (∀ t, report k ≠ mark t) ∧ (∀ t, report k ≠ out t))
    (i : Fin n → ℕ) (u : Fin n → ℕ → Fin l)
    (hs : ∀ p p', (∀ v, (∃ j ≤ i p, u p j = v) ↔ (∃ j ≤ i p', u p' j = v)) → p = p')
    (Y : Fin n → V r) (π : D → Fin n) (z : D → V r) (T : D → V o)
    (hc : ∀ j k, π j = π k → z j = z k → T j = T k) :
    ∃ F₂ F₄ F₆, ∃ (s t : ℝ) (c : V l),
      semanticGated a l F₂ ∧ semanticGated a n F₄ ∧
      semanticGated a (Fintype.card D) F₆ ∧ 0 < s ∧ 0 < t ∧
      let x₂ := fun k => semanticUpdate eps he F₂ (x k)
      let x₃ := fun p => semanticThird eps he w b (i p) (fun j => x₂ (u p j))
      let x₄ := fun p => semanticUpdate eps he F₄ (x₃ p)
      let x₅ := fun j => semanticNode out (x₄ (π j)) (s • z j)
      (∀ k, semanticNorm eps he (x₂ k) w = c k) ∧
      (∀ p, semanticSelect mark (semanticNorm eps he (x₄ p)) = s • Y p) ∧
      (∀ j, (t⁻¹:ℝ) • semanticSelect report
        (semanticNorm eps he (semanticUpdate eps he F₆ (x₅ j))) = T j) := by
  obtain ⟨F₂,c,h₂,hc₂,hsep,hanc,hkeep⟩ :=
    semantic_second_third a w b eps he x hx ha hw hb haw hab hbw i u hs
  let x₂ := fun k => semanticUpdate eps he F₂ (x k)
  let x₃ := fun p => semanticThird eps he w b (i p) (fun j => x₂ (u p j))
  have hi : Function.Injective x₃ := fun p p' h => hsep (congrFun h b)
  have hz : ∀ p k, x₃ p (mark k) = 0 := fun p k =>
    (hkeep (mark k) (hm k).2.1 (hm k).2.2.1 p).trans ((hm k).1 _)
  obtain ⟨s,F₄,hsp,h₄,hv,hb₄,hk₄⟩ := semantic_fourth a b mark eps he x₃ Y hanc
    hz hi hsep (fun k => (hm k).2.2.1.symm)
  let x₄ := fun p => semanticUpdate eps he F₄ (x₃ p)
  let x₅ := fun j => semanticNode out (x₄ (π j)) (s • z j)
  have ha₅ : ∀ j, x₅ j a = 1 := by
    intro j
    have e := (hk₄ (π j) a (fun k => (hm k).2.2.2.symm)).trans (hanc (π j))
    change x₄ (π j) a = 1 at e
    simp only [x₅,semanticNode,Pi.add_apply,e,
      semantic_insert_off out _ a (fun k => (hout k).1),add_zero]
  have hr₅ : ∀ j k, x₅ j (report k) = 0 := by
    intro j k
    obtain ⟨hrx,hrw,hrb,hrm,hro⟩ := hr k
    have e : x₄ (π j) (report k) = 0 := (hk₄ _ _ hrm).trans
      ((hkeep _ hrw hrb (π j)).trans (hrx _))
    simp [x₅,semanticNode,e,semantic_insert_off out _ _ hro]
  have agree : ∀ j k, x₅ j = x₅ k → T j = T k := by
    intro j k h
    obtain ⟨hp,heq⟩ := (semantic_node_equal x₄ b out (fun k => (hout k).2)
      hb₄ (π j) (π k) (s • z j) (s • z k)).mp h
    have eq : s • (z j - z k) = 0 := by rw [smul_sub,heq,sub_self]
    exact hc j k hp (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left hsp.ne'))
  obtain ⟨t,F₆,ht,h₆,hT,_⟩ := semantic_vector_register a report eps he x₅ T ha₅ hr₅ agree
  refine ⟨F₂,F₄,F₆,s,t,c,h₂,h₄,h₆,hsp,ht,hc₂,hv,fun j => ?_⟩
  change t⁻¹ • semanticSelect report
    (semanticNorm eps he (semanticUpdate eps he F₆ (x₅ j))) = T j
  rw [hT,inv_smul_smul₀ ht.ne']

/- Paper statement 464 (partial). -/
theorem semantic_width_budget (q L n l d f : ℕ)
    (hL : 1 ≤ L) (hn : n ≤ 64*(L+1)) (hl : l ≤ (L+1)*q)
    (hd : q+20 ≤ d) (hf : max (max (3*L*q+1) (64*(L+1)+1)) 145 ≤ f) :
    q+4+4+4+4 ≤ d ∧ l ≤ f ∧ n ≤ f ∧ 16+64+64 ≤ f := by
  have := Nat.mul_le_mul_right q (show L+1 ≤ 3*L by omega)
  omega

end

end LTIntRelease.LTInt.P05

