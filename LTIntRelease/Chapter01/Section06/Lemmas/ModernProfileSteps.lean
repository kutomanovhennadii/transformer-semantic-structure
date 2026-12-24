/- Helper lemmas for Section 1.6, Theorem 97 (the realization bridge): the division of the profile
`modernProfile` into steps (Definition 3) has exactly one live vertex at each boundary, the residual
stream; the steps, the readout and the input map are the library maps `finiteStep`, `readoutOf` and
`embeddingOf` composed with coordinate projections, so they are jointly `C^1`, and the steps are
prefix consistent (Definition 8). The number of vertices of the graph is `6 L + 1`. The identification
`modernLiveEquiv` of the live space of every boundary with the working state of one position shows
that the instance `LengthStack.ofStack` of the stack of the library is the instance
`LengthStack.ofDivision` of the steps of the profile, and that the readout of the division is the
readout of the stack. -/
import LTIntRelease.Chapter01.Section06.Lemmas.ModernProfileOperate
import LTIntRelease.Chapter01.Section06.Lemmas.LengthStacks

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11.ParameterProfile
open LTIntRelease.Literature.ModernCausal
open DenseHeads LocalMaps

/-! ### The number of vertices -/

/-- The vertices of the graph of the profile as a sum of six copies of the layers. -/
def ModernVertex.equivSum (L : ℕ) : ModernVertex L ≃
    Fin (L + 1) ⊕ (Fin L ⊕ (Fin L ⊕ (Fin L ⊕ (Fin L ⊕ Fin L)))) where
  toFun := fun v => match v with
    | .stream k => Sum.inl k
    | .attNorm l => Sum.inr (Sum.inl l)
    | .attn l => Sum.inr (Sum.inr (Sum.inl l))
    | .attAdd l => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | .ffNorm l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
    | .ffn l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))
  invFun := fun s => match s with
    | Sum.inl k => .stream k
    | Sum.inr (Sum.inl l) => .attNorm l
    | Sum.inr (Sum.inr (Sum.inl l)) => .attn l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => .attAdd l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) => .ffNorm l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))) => .ffn l
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun s => by rcases s with k | l | l | l | l | l <;> rfl

/-- The graph of the profile with `L` layers has `6 L + 1` vertices: the `L + 1` residual streams and
five vertices in each layer. -/
theorem modernVertex_card (L : ℕ) : Fintype.card (ModernVertex L) = 6 * L + 1 := by
  rw [Fintype.card_congr (ModernVertex.equivSum L)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-! ### The live vertices -/

/-- If the vertex `u` has been computed by boundary `ℓ` and is read by a vertex `v` computed after
this boundary, then `u` is the residual stream `ℓ`. -/
theorem live_aux {L ℓ : ℕ} (hℓ : ℓ ≤ L) {u v : ModernVertex L} (he : ModernVertex.edge u v)
    (hs : u.stage ≤ ℓ) (hlt : ℓ < v.stage) :
    u = ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ := by
  cases v with
  | stream k =>
    obtain ⟨l, rfl, hu | hu⟩ := he <;> subst hu <;>
      simp only [ModernVertex.stage, Fin.val_succ] at hs hlt <;> exfalso <;> omega
  | attNorm l =>
    subst he
    simp only [ModernVertex.stage, Fin.coe_castSucc] at hs hlt
    exact congrArg ModernVertex.stream (Fin.ext (by show (l : ℕ) = ℓ; omega))
  | attn l =>
    subst he
    simp only [ModernVertex.stage] at hs hlt
    exfalso
    omega
  | attAdd l =>
    rcases he with he | he <;> subst he
    · simp only [ModernVertex.stage, Fin.coe_castSucc] at hs hlt
      exact congrArg ModernVertex.stream (Fin.ext (by show (l : ℕ) = ℓ; omega))
    · simp only [ModernVertex.stage] at hs hlt
      exfalso
      omega
  | ffNorm l =>
    subst he
    simp only [ModernVertex.stage] at hs hlt
    exfalso
    omega
  | ffn l =>
    subst he
    simp only [ModernVertex.stage] at hs hlt
    exfalso
    omega

section Live
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ)

/-- At boundary `ℓ ≤ L` the live vertices of the division are exactly the residual stream `ℓ`: the
other vertices of the layers are used only inside the step. -/
theorem eq_stream_of_live {ℓ : ℕ} (hℓ : ℓ ≤ L) {u : ModernVertex L}
    (h : (modernDivision A O d L w ε cap).Live ℓ u) :
    u = ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ := by
  obtain ⟨hs, hv | hr⟩ := h
  · obtain ⟨v, he, hlt⟩ := hv
    exact live_aux hℓ he hs hlt
  · have hr' : u = ModernVertex.stream (Fin.last L) := hr
    subst hr'
    have hs' : L ≤ ℓ := hs
    exact congrArg ModernVertex.stream (Fin.ext (by show L = ℓ; omega))

/-- The residual stream `ℓ` is live at boundary `ℓ ≤ L`. -/
theorem live_stream {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    (modernDivision A O d L w ε cap).Live ℓ (ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) := by
  refine ⟨by show ℓ ≤ ℓ; exact le_rfl, ?_⟩
  by_cases h : ℓ < L
  · exact Or.inl ⟨ModernVertex.attNorm ⟨ℓ, h⟩, rfl, Nat.lt_succ_self ℓ⟩
  · have hL : ℓ = L := by omega
    subst hL
    exact Or.inr rfl

/-- The residual stream at boundary `ℓ ≤ L`, read from the complete state `x`: the only live component. -/
def liveStream {n ℓ : ℕ} (hℓ : ℓ ≤ L) (x : (modernDivision A O d L w ε cap).StateSpace ℓ n) :
    Fin n → V (d + 1) :=
  fun j => x j ⟨ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ⟩, live_stream A O d L w ε cap hℓ⟩

end Live

/-! ### The steps are the blocks of the library -/

section StepEq
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ)

/-- The values computed by step `l` from any complete state satisfy the equations of layer `l`. -/
theorem layerEqs_valuesFrom {n : ℕ} (z : Fin (modernParamCount A O d L w) → ℝ) (l : Fin L)
    (x : (modernDivision A O d L w ε cap).StateSpace l.val n) :
    LayerEqs ε cap z l ((modernDivision A O d L w ε cap).valuesFrom l.val x (z, ())) :=
  ⟨(modernDivision A O d L w ε cap).valuesFrom_later l.val x (z, ()) (ModernVertex.stream l.succ)
      (by show l.val < l.val + 1; omega),
    (modernDivision A O d L w ε cap).valuesFrom_later l.val x (z, ()) (ModernVertex.attNorm l)
      (by show l.val < l.val + 1; omega),
    (modernDivision A O d L w ε cap).valuesFrom_later l.val x (z, ()) (ModernVertex.attn l)
      (by show l.val < l.val + 1; omega),
    (modernDivision A O d L w ε cap).valuesFrom_later l.val x (z, ()) (ModernVertex.attAdd l)
      (by show l.val < l.val + 1; omega),
    (modernDivision A O d L w ε cap).valuesFrom_later l.val x (z, ()) (ModernVertex.ffNorm l)
      (by show l.val < l.val + 1; omega),
    (modernDivision A O d L w ε cap).valuesFrom_later l.val x (z, ()) (ModernVertex.ffn l)
      (by show l.val < l.val + 1; omega)⟩

/-- Step `ℓ` of the profile is the block `ℓ` of the library applied to the residual stream (the
function `finiteStep`): the only live component after the step is the new residual stream. -/
theorem step_eq (he : 0 < ε) {ℓ : ℕ} (hℓ : ℓ < L) {n : ℕ}
    (x : (modernDivision A O d L w ε cap).StateSpace ℓ n)
    (θ : Fin (modernParamCount A O d L w) → ℝ) (i : Fin n)
    (u : {u // (modernDivision A O d L w ε cap).Live (ℓ + 1) u}) :
    (modernDivision A O d L w ε cap).step n ℓ (x, (θ, ())) i u =
      finiteStep ε he ℓ n (liveStream A O d L w ε cap hℓ.le x, modernTheta A O d L w θ) i := by
  obtain ⟨u, hu⟩ := u
  have hu' := eq_stream_of_live A O d L w ε cap (Nat.succ_le_of_lt hℓ) hu
  subst hu'
  have hf := layerEqs_valuesFrom A O d L w ε cap θ ⟨ℓ, hℓ⟩ x
  have hx : ∀ j : Fin n,
      (modernDivision A O d L w ε cap).valuesFrom ℓ x (θ, ())
          (ModernVertex.stream (Fin.castSucc (⟨ℓ, hℓ⟩ : Fin L))) j =
        A01.extendStream (liveStream A O d L w ε cap hℓ.le x) (fun _ => 0) j.val := by
    intro j
    rw [A01.extendStream_inside]
    exact congrFun ((modernDivision A O d L w ε cap).valuesFrom_live ℓ x (θ, ())
      (ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ.le⟩)
      (live_stream A O d L w ε cap hℓ.le)) j
  have key := hf.value_layer he
    (A01.extendStream (liveStream A O d L w ε cap hℓ.le x) (fun _ => 0)) hx i
  have e : finiteStep ε he ℓ n (liveStream A O d L w ε cap hℓ.le x, modernTheta A O d L w θ) i =
      DenseDecoder.blockEval
        (blockOf ε he (layerWeights (modernTheta A O d L w θ) ⟨ℓ, hℓ⟩))
        (A01.extendStream (liveStream A O d L w ε cap hℓ.le x) (fun _ => 0)) i.val := by
    unfold finiteStep
    rw [dif_pos hℓ]
  exact key.trans e.symm

/-- Every point is in the domain of every step: the operators are defined everywhere. -/
theorem mem_stepDomain {ℓ n : ℕ}
    (p : (modernDivision A O d L w ε cap).StateSpace ℓ n ×
      ((modernProfile A O d L w ε cap).ParamSpace × (modernProfile A O d L w ε cap).Ext)) :
    p ∈ (modernDivision A O d L w ε cap).stepDomain n ℓ :=
  ⟨Set.mem_univ _, fun v _ _ _ => by cases v <;> exact Set.mem_univ _⟩

/-- The readout of the division at the complete state after the last step is the readout of the
library applied to the last residual stream. -/
theorem readoutOf_eq (he : 0 < ε) {n : ℕ}
    (x : (modernDivision A O d L w ε cap).StateSpace (modernDivision A O d L w ε cap).numSteps n)
    (θ : Fin (modernParamCount A O d L w) → ℝ) (i : Fin n) (b : O) :
    (modernDivision A O d L w ε cap).readoutOf x (θ, ()) i b =
      evalMap (readoutOf ε he (modernTheta A O d L w θ))
        (liveStream A O d L w ε cap (le_refl L) x i) b :=
  modernReadout_eq ε θ he
    (fun j u => x j ⟨u.1, (modernDivision A O d L w ε cap).stage_le u.1, Or.inr u.2⟩) i b

/-- The input map of the division is the embedding of the library. -/
theorem inputState_eq {n : ℕ} (a : Fin n → A) (θ : Fin (modernParamCount A O d L w) → ℝ)
    (i : Fin n) (u : {u // (modernDivision A O d L w ε cap).Live 0 u}) :
    (modernDivision A O d L w ε cap).inputState a (θ, ()) i u =
      embeddingOf (modernTheta A O d L w θ) (a i) := by
  obtain ⟨u, hu⟩ := u
  have hu' := eq_stream_of_live A O d L w ε cap (Nat.zero_le L) hu
  subst hu'
  exact value_stream_zero ε cap θ a i

end StepEq

/-! ### Smoothness -/

instance modernExtNormedAddCommGroup (A O : Type) [Fintype A] [Fintype O] (d L : ℕ)
    (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ) : NormedAddCommGroup (modernProfile A O d L w ε cap).Ext :=
  inferInstanceAs (NormedAddCommGroup Unit)

instance modernExtNormedSpace (A O : Type) [Fintype A] [Fintype O] (d L : ℕ)
    (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ) : NormedSpace ℝ (modernProfile A O d L w ε cap).Ext :=
  inferInstanceAs (NormedSpace ℝ Unit)

instance modernOutputNormedAddCommGroup (A O : Type) [Fintype A] [Fintype O] (d L : ℕ)
    (w : Fin L → ℕ) (ε : ℝ) (cap n : ℕ) : NormedAddCommGroup ((modernProfile A O d L w ε cap).Output n) :=
  inferInstanceAs (NormedAddCommGroup (Fin n → O → ℝ))

instance modernOutputNormedSpace (A O : Type) [Fintype A] [Fintype O] (d L : ℕ)
    (w : Fin L → ℕ) (ε : ℝ) (cap n : ℕ) : NormedSpace ℝ ((modernProfile A O d L w ε cap).Output n) :=
  inferInstanceAs (NormedSpace ℝ (Fin n → O → ℝ))

section Smooth
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ)

/-- The passage from the coordinates of the parameter space of the profile to the parameters of the
library is linear, hence smooth. -/
theorem modernTheta_contDiff : ContDiff ℝ 1 (modernTheta A O d L w) :=
  contDiff_pi.mpr fun s => contDiff_apply ℝ ℝ (slotEquiv A O d L w s)

/-- The residual stream read from the complete state is a coordinate of the state, hence smooth. -/
theorem liveStream_contDiff {n ℓ : ℕ} (hℓ : ℓ ≤ L) (i : Fin n) :
    ContDiff ℝ 1 (fun x : (modernDivision A O d L w ε cap).StateSpace ℓ n =>
      liveStream A O d L w ε cap hℓ x i) := by
  have h1 : ContDiff ℝ 1 (fun x : (modernDivision A O d L w ε cap).StateSpace ℓ n => x i) :=
    contDiff_pi.mp contDiff_id i
  have h2 : ContDiff ℝ 1 (fun y : (modernDivision A O d L w ε cap).LiveSpace ℓ =>
      y ⟨ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ⟩, live_stream A O d L w ε cap hℓ⟩) :=
    contDiff_pi.mp contDiff_id _
  exact h2.comp h1

/-- Each step of the division is jointly `C^1` in the state and the parameters. -/
theorem step_contDiff (he : 0 < ε) {ℓ : ℕ} (hℓ : ℓ < L) (n : ℕ) :
    ContDiff ℝ 1 ((modernDivision A O d L w ε cap).step n ℓ) := by
  have hΦ : ContDiff ℝ 1 (fun p : (modernDivision A O d L w ε cap).StateSpace ℓ n ×
      ((modernProfile A O d L w ε cap).ParamSpace × (modernProfile A O d L w ε cap).Ext) =>
      ((liveStream A O d L w ε cap hℓ.le p.1, modernTheta A O d L w p.2.1) :
        (Fin n → V (d + 1)) × Theta A O d L w)) := by
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_pi.mpr fun j => (liveStream_contDiff A O d L w ε cap hℓ.le j).comp contDiff_fst
    · exact (modernTheta_contDiff A O d L w).comp (contDiff_fst.comp contDiff_snd)
  have hc := (finiteStep_C1 (A := A) (O := O) (d := d) (L := L) (w := w) ε he ℓ n).comp hΦ
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun u => ?_
  have hi := contDiff_pi.mp hc i
  have e : (fun p : (modernDivision A O d L w ε cap).StateSpace ℓ n ×
      ((modernProfile A O d L w ε cap).ParamSpace × (modernProfile A O d L w ε cap).Ext) =>
        (modernDivision A O d L w ε cap).step n ℓ p i u) =
      fun p => finiteStep ε he ℓ n (liveStream A O d L w ε cap hℓ.le p.1,
        modernTheta A O d L w p.2.1) i :=
    funext fun p => step_eq A O d L w ε cap he hℓ p.1 p.2.1 i u
  rw [e]
  exact hi

/-- The composition of all the steps is `C^1` on its domain. -/
theorem run_contDiffOn (he : 0 < ε) (n : ℕ) :
    ContDiffOn ℝ 1 (A01.runOn ((modernDivision A O d L w ε cap).step n)
        (modernDivision A O d L w ε cap).numSteps)
      (A01.runDomain ((modernDivision A O d L w ε cap).step n)
        ((modernDivision A O d L w ε cap).stepDomain n) (modernDivision A O d L w ε cap).numSteps) :=
  A01.contDiffOn_run_finite _ _ _ fun _ hℓ =>
    (step_contDiff A O d L w ε cap he hℓ n).contDiffOn

/-- The output readout of the division is jointly `C^1` in the last state and the parameters. -/
theorem readout_contDiff (he : 0 < ε) (n : ℕ) :
    ContDiff ℝ 1 (fun p : (modernDivision A O d L w ε cap).StateSpace
        (modernDivision A O d L w ε cap).numSteps n ×
        ((modernProfile A O d L w ε cap).ParamSpace × (modernProfile A O d L w ε cap).Ext) =>
      (modernDivision A O d L w ε cap).readoutOf p.1 p.2) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun b => ?_
  have hΦ : ContDiff ℝ 1 (fun p : (modernDivision A O d L w ε cap).StateSpace
        (modernDivision A O d L w ε cap).numSteps n ×
        ((modernProfile A O d L w ε cap).ParamSpace × (modernProfile A O d L w ε cap).Ext) =>
      ((liveStream A O d L w ε cap (le_refl L) p.1 i, modernTheta A O d L w p.2.1) :
        V (d + 1) × Theta A O d L w)) := by
    refine ContDiff.prodMk ?_ ?_
    · exact (liveStream_contDiff A O d L w ε cap (le_refl L) i).comp contDiff_fst
    · exact (modernTheta_contDiff A O d L w).comp (contDiff_fst.comp contDiff_snd)
  have hb := contDiff_pi.mp ((readout_C1 (A := A) (O := O) (d := d) (L := L) (w := w) ε he).comp hΦ) b
  have e : (fun p : (modernDivision A O d L w ε cap).StateSpace
        (modernDivision A O d L w ε cap).numSteps n ×
        ((modernProfile A O d L w ε cap).ParamSpace × (modernProfile A O d L w ε cap).Ext) =>
        (modernDivision A O d L w ε cap).readoutOf p.1 p.2 i b) =
      fun p => evalMap (readoutOf ε he (modernTheta A O d L w p.2.1))
        (liveStream A O d L w ε cap (le_refl L) p.1 i) b :=
    funext fun p => readoutOf_eq A O d L w ε cap he p.1 p.2.1 i b
  rw [e]
  exact hb

/-- The input map of the division is `C^1` in the parameters. -/
theorem input_contDiff {n : ℕ} (a : Fin n → A) :
    ContDiff ℝ 1 (fun θ : (modernProfile A O d L w ε cap).ParamSpace =>
      (modernDivision A O d L w ε cap).inputState a (θ, ())) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun u => ?_
  have e : (fun θ : (modernProfile A O d L w ε cap).ParamSpace =>
      (modernDivision A O d L w ε cap).inputState a (θ, ()) i u) =
      fun θ => embeddingOf (modernTheta A O d L w θ) (a i) :=
    funext fun θ => inputState_eq A O d L w ε cap a θ i u
  rw [e]
  exact (embedding_C1 (A := A) (O := O) (d := d) (L := L) (w := w) (a i)).comp
    (modernTheta_contDiff A O d L w)

end Smooth

/-! ### Prefix consistency -/

section Prefix
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ)

/-- Definition 8 for the steps of the division: the steps are prefix consistent for every maximal
length (the steps of the division are the blocks of the library, which read only the earlier
positions). -/
theorem step_prefixConsistent (he : 0 < ε) :
    PrefixConsistentSteps (E := fun ℓ _ => (modernDivision A O d L w ε cap).LiveSpace ℓ) cap
      (modernDivision A O d L w ε cap).numSteps
      (fun ℓ n => (modernDivision A O d L w ε cap).stepDomain n ℓ)
      (fun ℓ n => (modernDivision A O d L w ε cap).step n ℓ) := by
  intro ℓ hℓ m n hm h hn z _
  have hℓ' : ℓ < L := hℓ
  refine ⟨mem_stepDomain A O d L w ε cap _, ?_⟩
  funext i u
  have h1 := step_eq A O d L w ε cap he hℓ' z.1 z.2.1 (Fin.castLE h i) u
  have h2 := step_eq A O d L w ε cap he hℓ' (A01.restrictPrefix h z.1) z.2.1 i u
  have h3 := (finiteStep_consistent (A := A) (O := O) (d := d) (L := L) (w := w) ε he ℓ cap m n hm h hn
    (liveStream A O d L w ε cap hℓ'.le z.1, modernTheta A O d L w z.2.1) (Set.mem_univ _)).2
  calc (modernDivision A O d L w ε cap).step n ℓ z (Fin.castLE h i) u
      = finiteStep ε he ℓ n (liveStream A O d L w ε cap hℓ'.le z.1, modernTheta A O d L w z.2.1)
          (Fin.castLE h i) := h1
    _ = finiteStep ε he ℓ m (liveStream A O d L w ε cap hℓ'.le (A01.restrictPrefix h z.1),
          modernTheta A O d L w z.2.1) i := congrFun h3 i
    _ = (modernDivision A O d L w ε cap).step m ℓ (A01.restrictPrefix h z.1, z.2) i u := h2.symm

end Prefix

/-! ### The values of the profile at the parameters of the library -/

section AtParam
variable {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (cap : ℕ)

/-- The values of the residual streams of the profile at the parameter point `θ` of the library are
the states of the library model `modelOf ε he θ`. -/
theorem value_stream_at (he : 0 < ε) (θ : Theta A O d L w) {n : ℕ} (a : Fin n → A) (s : ℕ → A)
    (hs : ∀ j : Fin n, s j.val = a j) (k : Fin (L + 1)) (i : Fin n) :
    (modernProfile A O d L w ε cap).value a (modernParam A O d L w θ, ()) (ModernVertex.stream k) i =
      DenseDecoder.states (modelOf ε he θ) s k.val i.val := by
  have h := value_stream ε cap (modernParam A O d L w θ) he a s hs k i
  rw [modernTheta_modernParam] at h
  exact h

/-- The output of the profile at the parameter point `θ` of the library is the logits of the library
model `modelOf ε he θ`. -/
theorem output_at (he : 0 < ε) (θ : Theta A O d L w) {n : ℕ} (a : Fin n → A) (s : ℕ → A)
    (hs : ∀ j : Fin n, s j.val = a j) (i : Fin n) (b : O) :
    (modernProfile A O d L w ε cap).output a (modernParam A O d L w θ, ()) i b =
      DenseDecoder.logits (modelOf ε he θ) s i.val b := by
  have h := output_eq ε cap (modernParam A O d L w θ) he a s hs i b
  rw [modernTheta_modernParam] at h
  exact h

end AtParam

/-! ### The profile as an instance of the class of the component conditions -/

section LiveEquiv
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) (ε : ℝ) (cap : ℕ)

/-- The identification of the live space of the division of the profile at boundary `ℓ ≤ L` with the
working state of one position: the only live vertex is the residual stream `ℓ`
(`eq_stream_of_live`, `live_stream`), and its value is a vector of `d + 1` coordinates. -/
def modernLiveEquiv (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    (modernDivision A O d L w ε cap).LiveSpace ℓ ≃ WorkingState (d + 1) where
  toFun y := y ⟨ModernVertex.stream ⟨ℓ, Nat.lt_succ_of_le hℓ⟩, live_stream A O d L w ε cap hℓ⟩
  invFun x := fun _ => x
  left_inv y := by
    funext u
    obtain ⟨u, hu⟩ := u
    have h := eq_stream_of_live A O d L w ε cap hℓ hu
    subst h
    rfl
  right_inv x := rfl

end LiveEquiv

section Bridge
variable {A O : Type} [Fintype A] [Fintype O] {d : ℕ} (P : A11.Program d) (emb : A → A11.Work d)
  (r : O → Fin d) (ε : ℝ) (he : 0 < ε) (m : ℕ) (cap : ℕ)

/-- The instance `LengthStack.ofStack M` of the stack `M = modernStack` of the library is the instance
`LengthStack.ofDivision` of the steps of the division of the profile `modernProfile` at the parameters
`modernParam (witnessTheta …)`: the blocks of the stack are the steps of the profile on the states of
the boundaries, identified by `modernLiveEquiv` with the working states of one position, and the
embedding, the representation and the readout are those of the stack. -/
theorem modern_ofStack_eq_ofDivision :
    LengthStack.ofStack (A11.Modern.modernStack P emb r ε he m) =
      LengthStack.ofDivision (modernDivision A O d P.depth (widths P) ε cap)
        ⟨modernParam A O d P.depth (widths P)
          (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m)), Set.mem_univ _⟩ () P rfl (d + 1)
        (stackRepresentation (A11.Modern.modernStack P emb r ε he m))
        (modernLiveEquiv A O d P.depth (widths P) ε cap)
        (A11.Modern.modernStack P emb r ε he m).embed
        (A11.Modern.modernStack P emb r ε he m).readout := by
  have hblock : ∀ (n : ℕ) (l : Fin P.depth) (u : WorkingSequence n (d + 1)) (i : Fin n),
      (A11.Modern.modernStack P emb r ε he m).block l (extendSequence u) i =
        modernLiveEquiv A O d P.depth (widths P) ε cap (l.val + 1) (by have := l.2; omega)
          ((modernDivision A O d P.depth (widths P) ε cap).step n l.val
            (fun j => (modernLiveEquiv A O d P.depth (widths P) ε cap l.val
              (by have := l.2; omega)).symm (u j),
              (modernParam A O d P.depth (widths P)
                (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m)), ())) i) := by
    intro n l u i
    have hl : l.val < P.depth := l.2
    refine Eq.trans ?_ (step_eq A O d P.depth (widths P) ε cap he hl _ _ i
      ⟨ModernVertex.stream ⟨l.val + 1, Nat.lt_succ_of_le hl⟩,
        live_stream A O d P.depth (widths P) ε cap hl⟩).symm
    unfold finiteStep
    rw [dif_pos hl, modernTheta_modernParam]
    have hw := witness_blocks P emb r ε (BOSCode.q m) (Hardy.N m) he l
    exact congrFun (congrFun (congrArg DenseDecoder.blockEval hw.symm) (extendSequence u)) i.val
  unfold LengthStack.ofStack LengthStack.ofDivision
  congr 1
  funext n l u i
  exact hblock n l u i

/-- The readout of the division of the profile on every state of the last boundary is the readout of
the stack `modernStack` of the state of the position, identified by `modernLiveEquiv`. -/
theorem modern_readoutOf_eq_readout (n : ℕ)
    (x : (modernDivision A O d P.depth (widths P) ε cap).StateSpace P.depth n) (i : Fin n) (b : O) :
    (modernDivision A O d P.depth (widths P) ε cap).readoutOf x
        (modernParam A O d P.depth (widths P)
          (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m)), ()) i b =
      (A11.Modern.modernStack P emb r ε he m).readout
        (modernLiveEquiv A O d P.depth (widths P) ε cap P.depth le_rfl (x i)) b := by
  rw [readoutOf_eq A O d P.depth (widths P) ε cap he x _ i b, modernTheta_modernParam]
  exact witness_readout P emb r ε (BOSCode.q m) (Hardy.N m) he _ b

/-- Definition 94 for the profile `modernProfile`: the output scores of the instance
`LengthStack.ofDivision` of the steps of the profile at the position `i` of every text of length
`1 ≤ n ≤ cap` are the output of the profile (`LengthStack.ofDivision_scores`). -/
theorem modern_scores_eq_output (n : ℕ) (a : Fin n → A) (hn : 1 ≤ n) (hc : n ≤ cap) (i : Fin n) :
    (LengthStack.ofDivision (modernDivision A O d P.depth (widths P) ε cap)
        ⟨modernParam A O d P.depth (widths P)
          (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m)), Set.mem_univ _⟩ () P rfl (d + 1)
        (stackRepresentation (A11.Modern.modernStack P emb r ε he m))
        (modernLiveEquiv A O d P.depth (widths P) ε cap)
        (A11.Modern.modernStack P emb r ε he m).embed
        (A11.Modern.modernStack P emb r ε he m).readout).scores n a i =
      (modernProfile A O d P.depth (widths P) ε cap).output a
        (modernParam A O d P.depth (widths P)
          (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m)), ()) i := by
  refine LengthStack.ofDivision_scores (modernDivision A O d P.depth (widths P) ε cap)
    _ _ _ _ _ _ _ _ _ ?_ (fun n (y : Fin n → O → ℝ) i => y i) ?_ n a
    (modernProfile_admissible ε cap _ a hn hc) i
  · intro n a
    funext i
    have h := inputState_eq A O d P.depth (widths P) ε cap a
      (modernParam A O d P.depth (widths P) (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m))) i
      ⟨ModernVertex.stream ⟨0, Nat.succ_pos _⟩, live_stream A O d P.depth (widths P) ε cap
        (Nat.zero_le _)⟩
    rw [modernTheta_modernParam] at h
    exact h.symm
  · intro n x i
    funext b
    exact modern_readoutOf_eq_readout P emb r ε he m cap n x i b

end Bridge

end
end LTIntRelease.LTInt.Ch1
