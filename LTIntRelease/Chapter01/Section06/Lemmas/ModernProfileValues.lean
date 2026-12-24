/- Helper lemmas for Section 1.6, Theorem 97 (the realization bridge): the values of all the streams
and the output of the profile `modernProfile` of Definition 1 are those of the library model
`modelOf` of the dense decoder (`value_stream`, `output_eq` in `ModernProfileOperate.lean`); this
file shows that the operators of the profile are the softmax aggregate of Definition 13 and RMSNorm
of Definition 19, the formulas of the library. -/
import LTIntRelease.Chapter01.Section06.Lemmas.ModernProfile

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11.ParameterProfile
open LTIntRelease.Literature.ModernCausal
open DenseHeads LocalMaps

/-! ### The values received by a vertex -/

section Predecessors
variable {d L : ℕ}

theorem modernIn_of_unique {v u₀ : ModernVertex L}
    (h : ∀ u, (modernGraph d L).edge u v ↔ u = u₀) (y : (modernGraph d L).InSpace v) :
    modernIn d L v y = y ⟨u₀, (h u₀).2 rfl⟩ := by
  classical
  funext j
  unfold modernIn
  rw [Fintype.sum_eq_single (⟨u₀, (h u₀).2 rfl⟩ : {u // (modernGraph d L).edge u v})]
  intro u hu
  exact absurd (Subtype.ext ((h u.1).1 u.2)) hu

theorem modernIn_of_pair {v a b : ModernVertex L} (hab : a ≠ b)
    (h : ∀ u, (modernGraph d L).edge u v ↔ u = a ∨ u = b) (y : (modernGraph d L).InSpace v) :
    modernIn d L v y = fun j => y ⟨a, (h a).2 (Or.inl rfl)⟩ j + y ⟨b, (h b).2 (Or.inr rfl)⟩ j := by
  classical
  funext j
  unfold modernIn
  rw [Fintype.sum_eq_add (⟨a, (h a).2 (Or.inl rfl)⟩ : {u // (modernGraph d L).edge u v})
    ⟨b, (h b).2 (Or.inr rfl)⟩]
  · intro hh
    exact hab (congrArg Subtype.val hh)
  · rintro u ⟨h1, h2⟩
    rcases (h u.1).1 u.2 with h3 | h3
    · exact absurd (Subtype.ext h3) h1
    · exact absurd (Subtype.ext h3) h2

theorem modernIn_attNorm (l : Fin L) (y : (modernGraph d L).InSpace (ModernVertex.attNorm l)) :
    modernIn d L (ModernVertex.attNorm l) y = y ⟨ModernVertex.stream l.castSucc, rfl⟩ :=
  modernIn_of_unique (fun _ => Iff.rfl) y

theorem modernIn_attn (l : Fin L) (y : (modernGraph d L).InSpace (ModernVertex.attn l)) :
    modernIn d L (ModernVertex.attn l) y = y ⟨ModernVertex.attNorm l, rfl⟩ :=
  modernIn_of_unique (fun _ => Iff.rfl) y

theorem modernIn_ffNorm (l : Fin L) (y : (modernGraph d L).InSpace (ModernVertex.ffNorm l)) :
    modernIn d L (ModernVertex.ffNorm l) y = y ⟨ModernVertex.attAdd l, rfl⟩ :=
  modernIn_of_unique (fun _ => Iff.rfl) y

theorem modernIn_ffn (l : Fin L) (y : (modernGraph d L).InSpace (ModernVertex.ffn l)) :
    modernIn d L (ModernVertex.ffn l) y = y ⟨ModernVertex.ffNorm l, rfl⟩ :=
  modernIn_of_unique (fun _ => Iff.rfl) y

theorem modernIn_attAdd (l : Fin L) (y : (modernGraph d L).InSpace (ModernVertex.attAdd l)) :
    modernIn d L (ModernVertex.attAdd l) y =
      fun j => y ⟨ModernVertex.stream l.castSucc, Or.inl rfl⟩ j +
        y ⟨ModernVertex.attn l, Or.inr rfl⟩ j :=
  modernIn_of_pair (by intro h; cases h) (fun _ => Iff.rfl) y

theorem edge_stream_succ (l : Fin L) (u : ModernVertex L) :
    (modernGraph d L).edge u (ModernVertex.stream l.succ) ↔
      u = ModernVertex.attAdd l ∨ u = ModernVertex.ffn l := by
  constructor
  · rintro ⟨l', hk, h⟩
    have := Fin.succ_inj.1 hk
    subst this
    exact h
  · intro h
    exact ⟨l, rfl, h⟩

theorem modernIn_stream_succ (l : Fin L)
    (y : (modernGraph d L).InSpace (ModernVertex.stream l.succ)) :
    modernIn d L (ModernVertex.stream l.succ) y =
      fun j => y ⟨ModernVertex.attAdd l, (edge_stream_succ l _).2 (Or.inl rfl)⟩ j +
        y ⟨ModernVertex.ffn l, (edge_stream_succ l _).2 (Or.inr rfl)⟩ j :=
  modernIn_of_pair (by intro h; cases h) (edge_stream_succ l) y

theorem notInput_attNorm (l : Fin L) :
    ¬ (modernGraph d L).IsInput (ModernVertex.attNorm l) := fun h =>
  ModernVertex.noConfusion (show ModernVertex.attNorm l = ModernVertex.stream 0 from h)

theorem notInput_attn (l : Fin L) : ¬ (modernGraph d L).IsInput (ModernVertex.attn l) := fun h =>
  ModernVertex.noConfusion (show ModernVertex.attn l = ModernVertex.stream 0 from h)

theorem notInput_attAdd (l : Fin L) : ¬ (modernGraph d L).IsInput (ModernVertex.attAdd l) := fun h =>
  ModernVertex.noConfusion (show ModernVertex.attAdd l = ModernVertex.stream 0 from h)

theorem notInput_ffNorm (l : Fin L) : ¬ (modernGraph d L).IsInput (ModernVertex.ffNorm l) := fun h =>
  ModernVertex.noConfusion (show ModernVertex.ffNorm l = ModernVertex.stream 0 from h)

theorem notInput_ffn (l : Fin L) : ¬ (modernGraph d L).IsInput (ModernVertex.ffn l) := fun h =>
  ModernVertex.noConfusion (show ModernVertex.ffn l = ModernVertex.stream 0 from h)

theorem notInput_stream_succ (l : Fin L) :
    ¬ (modernGraph d L).IsInput (ModernVertex.stream l.succ) := fun h =>
  Fin.succ_ne_zero l (ModernVertex.stream.inj (show ModernVertex.stream l.succ = ModernVertex.stream 0
    from h))

end Predecessors

/-! ### The parameters seen by a vertex -/

section ParamSeen
variable {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ}

theorem slotParam_vertexParams (v : ModernVertex L) (θ : Fin (modernParamCount A O d L w) → ℝ)
    (s : Slot A O d L w) (hs : s ∈ modernSlots A O d L w v) :
    slotParam A O d L w v (fun k => θ k.1) s = θ (slotEquiv A O d L w s) := by
  classical
  unfold slotParam
  rw [dif_pos ⟨s, hs, rfl⟩]

theorem readoutParam_vertexParams (θ : Fin (modernParamCount A O d L w) → ℝ)
    (s : Slot A O d L w) (hs : s ∈ modernReadoutSlots A O d L w) :
    readoutParam A O d L w (fun k => θ k.1) s = θ (slotEquiv A O d L w s) := by
  classical
  unfold readoutParam
  rw [dif_pos ⟨s, hs, rfl⟩]

theorem modernTheta_modernParam (θ : Theta A O d L w) :
    modernTheta A O d L w (modernParam A O d L w θ) = θ := by
  funext s
  simp [modernTheta, modernParam]

end ParamSeen

/-! ### The operators are the formulas of the library -/

section Formulas
variable {d w : ℕ}

theorem rmsNorm_eq_rms (ε : ℝ) (he : 0 < ε) (g x : Fin (d + 1) → ℝ) :
    rmsNorm ε g 0 x = evalMap (rms g ε he) x := by
  funext i
  rw [rms_eval]
  simp [rmsNorm, normMap, mul_div_assoc]

theorem attnQuery_eq (p : BlockSlot d w → ℝ) (h : V (d + 1)) :
    attnQuery p h = evalMap (headOf p).query h := by
  funext a
  change (∑ j, queryKey p false a j * h j) =
    evalMap (affine (queryKey p false) (fun _ => 0)) h a
  rw [affine_eval, zero_add]

theorem attnKey_eq (p : BlockSlot d w → ℝ) (h : V (d + 1)) :
    attnKey p h = evalMap (headOf p).key h := by
  funext a
  change (∑ j, queryKey p true a j * h j) =
    evalMap (affine (queryKey p true) (fun _ => 0)) h a
  rw [affine_eval, zero_add]

theorem attnValue_eq (p : BlockSlot d w → ℝ) (h : V (d + 1)) :
    attnValue p h = evalMap (headOf p).value h := by
  funext c
  change (∑ j, valueMatrix p c j * h j) =
    evalMap (affine (valueMatrix p) (fun _ => 0)) h c
  rw [affine_eval, zero_add]

theorem score_headOf (p : BlockSlot d w → ℝ) (i j : ℕ) (x y : V (d + 1)) :
    score (headOf p) i j x y = ropeScore (attnQuery p x) (attnKey p y) ((j : ℤ) - (i : ℤ)) := by
  unfold score
  rw [headOf_sum p i j x y, ← attnQuery_eq, ← attnKey_eq]
  have hq : ((headOf p).qdim : ℝ) = 2 := by simp [headOf, affineHead]
  have hb : (headOf p).bias.eval i j = 0 := rfl
  unfold scoreScale
  rw [hq, hb]
  simp only [ropeScore, rope2Form, Int.cast_sub, Int.cast_natCast]
  ring

/-- The attention head depends on the parameters only through the attention slots. -/
theorem attentionMap_congr (p q : BlockSlot d w → ℝ)
    (h : ∀ b, IsAttnSlot b → p b = q b) : attentionMap p = attentionMap q := by
  have h1 : ∀ which a j, p (Sum.inr (Sum.inl (which, a, j))) = q (Sum.inr (Sum.inl (which, a, j))) :=
    fun which a j => h _ trivial
  have h2 : ∀ a j, p (Sum.inr (Sum.inr (Sum.inl (a, j)))) = q (Sum.inr (Sum.inr (Sum.inl (a, j)))) :=
    fun a j => h _ trivial
  have h3 : ∀ j a, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, a))))) =
      q (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, a))))) := fun j a => h _ trivial
  have hqk : queryKey p = queryKey q := by
    funext which a j; exact h1 which a j
  have hv : valueMatrix p = valueMatrix q := by
    funext a j; exact h2 a j
  have ho : outMatrix p = outMatrix q := by
    funext j a; exact h3 j a
  have hQ : attnQuery p = attnQuery q := by
    funext hi a
    simp only [attnQuery, hqk]
  have hK : attnKey p = attnKey q := by
    funext hi a
    simp only [attnKey, hqk]
  funext hi S j
  simp only [attentionMap, attnAggregate, attnWeight, hQ, hK, attnValue, hv, ho]

/-- The fully connected part depends on the parameters only through the slots of its matrices. -/
theorem swigluMap_congr (p q : BlockSlot d w → ℝ)
    (h : ∀ b, IsFFSlot b → p b = q b) : swigluMap p = swigluMap q := by
  have hg : gateUp p = gateUp q := by
    funext which a j; exact h _ trivial
  have hd : downMatrix p = downMatrix q := by
    funext j a; exact h _ trivial
  funext x c
  simp only [swigluMap, hg, hd]

theorem swigluMap_eq (p : BlockSlot d w → ℝ) (x : V (d + 1)) :
    swigluMap p x = evalMap (ffOf p) x := by
  funext c
  have hg : ∀ (which : Bool) (a : Fin w),
      (affine (gateUp p which) (fun _ => (0 : ℝ)) a).eval x = ∑ j, gateUp p which a j * x j := by
    intro which a
    have := affine_eval (gateUp p which) (fun _ => (0 : ℝ)) x a
    simpa using this
  show ∑ a : Fin w, downMatrix p c a *
      (siluFun (∑ j, gateUp p false a j * x j) * ∑ j, gateUp p true a j * x j) = _
  unfold ffOf
  rw [swiglu_eval, affine_eval, zero_add]
  apply Finset.sum_congr rfl
  intro a _
  simp only [hg, siluFun]

/-- The attention aggregate over the read arguments `F.val.map g` as a sum over `F`. -/
theorem attnAggregate_finset {ι : Type} (p : BlockSlot d w → ℝ) (hi : Fin (d + 1) → ℝ)
    (F : Finset ι) (g : ι → (Fin (d + 1) → ℝ) × ℤ) (c : Fin d) :
    attnAggregate p hi (F.val.map g) c =
      (∑ j ∈ F, attnWeight p hi (g j) * attnValue p (g j).1 c) /
        ∑ j ∈ F, attnWeight p hi (g j) := by
  unfold attnAggregate
  rw [Multiset.map_map, Multiset.map_map]
  rw [Finset.sum_div]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro j _
  simp only [Function.comp, div_mul_eq_mul_div]

theorem sum_filter_le {n : ℕ} (i : Fin n) (G : ℕ → ℝ) (H : Fin n → ℝ)
    (hGH : ∀ j : Fin n, G j.val = H j) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), H j = ∑ j ∈ Hardy.mask i.val, G j := by
  classical
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), H j
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), G j.val :=
        Finset.sum_congr rfl (fun j _ => (hGH j).symm)
    _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin n => j ≤ i)).map Fin.valEmbedding, G j :=
        (Finset.sum_map (Finset.univ.filter (fun j : Fin n => j ≤ i)) Fin.valEmbedding G).symm
    _ = ∑ j ∈ Hardy.mask i.val, G j := by
        congr 1
        ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Hardy.mask, Finset.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have := Fin.le_def.1 ha
          omega
        · intro hj
          have hjn : j < n := by have := i.isLt; omega
          exact ⟨⟨j, hjn⟩, Fin.le_def.2 (by simp; omega), rfl⟩

/-- The head of the profile (the softmax aggregate over the read arguments, `ropeScore`) is the head
`headOf` of the library. -/
theorem attentionMap_eq_headEval (p : BlockSlot d w → ℝ) {n : ℕ} (N : Fin n → V (d + 1))
    (u : State (d + 1)) (hu : ∀ j : Fin n, u j.val = N j) (i : Fin n) :
    attentionMap p (N i)
        ((Finset.univ.filter (fun j : Fin n => j ≤ i)).val.map
          fun j => (N j, (j.val : ℤ) - (i.val : ℤ))) =
      headEval (headOf p) u i.val := by
  classical
  funext c
  change _ = evalMap (affine (outMatrix p) (fun _ => 0)) (rawHead (headOf p) u i.val) c
  rw [affine_eval, zero_add]
  unfold attentionMap
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [attnAggregate_finset]
  have hscore : ∀ j : Fin n,
      Real.exp (score (headOf p) i.val j.val (u i.val) (u j.val)) =
        attnWeight p (N i) (N j, (j.val : ℤ) - (i.val : ℤ)) := by
    intro j
    rw [score_headOf, hu, hu]
    rfl
  have hval : ∀ j : Fin n, evalMap (headOf p).value (u j.val) a = attnValue p (N j) a := by
    intro j
    rw [hu, attnValue_eq]
  unfold rawHead HeadKernel.headVector HeadKernel.headCoord
    LTIntRelease.Literature.CausalPrediction.Resources.scalarMean LTIntRelease.Propagation.mean
  congr 1
  · exact sum_filter_le i
      (fun j => Real.exp (score (headOf p) i.val j (u i.val) (u j)) *
        evalMap (headOf p).value (u j) a)
      (fun j => attnWeight p (N i) (N j, (j.val : ℤ) - (i.val : ℤ)) * attnValue p (N j) a)
      (fun j => by simp only [hscore, hval])
  · exact sum_filter_le i
      (fun j => Real.exp (score (headOf p) i.val j (u i.val) (u j)))
      (fun j => attnWeight p (N i) (N j, (j.val : ℤ) - (i.val : ℤ)))
      (fun j => hscore j)

end Formulas

end
end LTIntRelease.LTInt.Ch1
