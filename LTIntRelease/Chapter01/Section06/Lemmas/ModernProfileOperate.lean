/- Helper lemmas for Section 1.6, Theorem 97 (the realization bridge): the values of the vertices of
the profile `modernProfile` of Definition 1 are computed vertex by vertex from the operators; the
value of every residual stream and the output of the profile are those of the library model `modelOf`
of the dense decoder (`value_stream`, `output_eq`); every text of admissible length is admissible; the
profile is positionally homogeneous. -/
import LTIntRelease.Chapter01.Section06.Definitions
import LTIntRelease.Chapter01.Section06.Lemmas.ModernProfileValues

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11.ParameterProfile
open LTIntRelease.Literature.ModernCausal
open DenseHeads LocalMaps

/-! ### The block of the library as a formula -/

section BlockFormula
variable {d w : ℕ}

theorem headSum_blockOf (ε : ℝ) (he : 0 < ε) (p : BlockSlot d w → ℝ) (x : State (d + 1)) (i : ℕ) :
    DenseDecoder.headSum (blockOf ε he p) x i =
      headEval (headOf p) (DenseDecoder.normalized (blockOf ε he p) x) i := by
  funext c
  unfold DenseDecoder.headSum
  rw [Finset.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin (blockOf ε he p).count)]
  · rfl
  · intro b _ hb
    exact absurd (Fin.ext (by have := b.2; change b.1 < 1 at this; change b.1 = 0; omega)) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The block of the library written by the formulas of the paragraph: the residual sum with the head
applied to the normalized stream, followed by the residual sum with the fully connected part applied to
the normalized result. -/
theorem blockEval_blockOf (ε : ℝ) (he : 0 < ε) (p : BlockSlot d w → ℝ) (x : State (d + 1)) (i : ℕ) :
    DenseDecoder.blockEval (blockOf ε he p) x i =
      fun c => (x i c + headEval (headOf p) (fun m => evalMap (rms (normGain p false) ε he) (x m)) i c) +
        evalMap (ffOf p) (evalMap (rms (normGain p true) ε he)
          (fun c => x i c +
            headEval (headOf p) (fun m => evalMap (rms (normGain p false) ε he) (x m)) i c)) c := by
  have hr : DenseDecoder.attResidual (blockOf ε he p) x i =
      fun c => x i c + headEval (headOf p) (fun m => evalMap (rms (normGain p false) ε he) (x m)) i c := by
    funext c
    unfold DenseDecoder.attResidual
    rw [congrFun (headSum_blockOf ε he p x i) c]
    exact add_zero _
  have e : DenseDecoder.blockEval (blockOf ε he p) x i =
      fun c => DenseDecoder.attResidual (blockOf ε he p) x i c +
        evalMap (ffOf p) (evalMap (rms (normGain p true) ε he)
          (DenseDecoder.attResidual (blockOf ε he p) x i)) c := rfl
  rw [e, hr]

end BlockFormula

/-- The state of the library model after `l + 1` blocks is the block `l` applied to the state after `l`
blocks. -/
theorem states_succ_modelOf {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ}
    (ε : ℝ) (he : 0 < ε) (θ' : Theta A O d L w) (s : ℕ → A) (l : Fin L) :
    DenseDecoder.states (modelOf ε he θ') s (l.succ : Fin (L + 1)).val =
      DenseDecoder.blockEval (blockOf ε he (layerWeights θ' l))
        (DenseDecoder.states (modelOf ε he θ') s (l.castSucc : Fin (L + 1)).val) := by
  have hd : l.val < (modelOf ε he θ').depth := l.isLt
  have h1 : DenseDecoder.states (modelOf ε he θ') s (l.val + 1) =
      if h : l.val < (modelOf ε he θ').depth then
        DenseDecoder.blockEval ((modelOf ε he θ').blocks ⟨l.val, h⟩)
          (DenseDecoder.states (modelOf ε he θ') s l.val)
      else DenseDecoder.states (modelOf ε he θ') s l.val := rfl
  exact h1.trans (dif_pos hd)

/-! ### The operators at the vertices -/

section Operate
variable {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (cap : ℕ)
  {n : ℕ} (z : Fin (modernParamCount A O d L w) → ℝ)

theorem isInput_stream_zero : (modernGraph d L).IsInput (ModernVertex.stream 0) := rfl

theorem value_stream_zero (a : Fin n → A) (i : Fin n) :
    (modernProfile A O d L w ε cap).value a (z, ()) (ModernVertex.stream 0) i =
      embeddingOf (modernTheta A O d L w z) (a i) := by
  rw [ArchitectureProfile.value_input (σ := modernProfile A O d L w ε cap) a (z, ())
    (ModernVertex.stream 0) isInput_stream_zero]
  funext c
  exact slotParam_vertexParams (ModernVertex.stream 0) z (Sum.inl (a i, c)) ⟨rfl, a i, c, rfl⟩

theorem operate_stream_succ (l : Fin L)
    (h : ¬ (modernProfile A O d L w ε cap).graph.IsInput (ModernVertex.stream l.succ))
    (y : Fin n → (modernGraph d L).InSpace (ModernVertex.stream l.succ)) (i : Fin n) :
    (modernProfile A O d L w ε cap).operate (ModernVertex.stream l.succ) h y (z, ()) i =
      fun c => y i ⟨ModernVertex.attAdd l, (edge_stream_succ l _).2 (Or.inl rfl)⟩ c +
        y i ⟨ModernVertex.ffn l, (edge_stream_succ l _).2 (Or.inr rfl)⟩ c :=
  modernIn_stream_succ l (y i)

theorem operate_attNorm (l : Fin L)
    (h : ¬ (modernProfile A O d L w ε cap).graph.IsInput (ModernVertex.attNorm l))
    (y : Fin n → (modernGraph d L).InSpace (ModernVertex.attNorm l)) (i : Fin n) :
    (modernProfile A O d L w ε cap).operate (ModernVertex.attNorm l) h y (z, ()) i =
      rmsNorm ε (normGain (layerWeights (modernTheta A O d L w z) l) false) 0
        (y i ⟨ModernVertex.stream l.castSucc, rfl⟩) := by
  have e1 : (modernProfile A O d L w ε cap).operate (ModernVertex.attNorm l) h y (z, ()) i =
      rmsNorm ε (fun j => slotParam A O d L w (ModernVertex.attNorm l) (fun k => z k.1)
        (blockSlot l (Sum.inl (false, j)))) 0 (modernIn d L (ModernVertex.attNorm l) (y i)) := rfl
  have hg : (fun j => slotParam A O d L w (ModernVertex.attNorm l) (fun k => z k.1)
        (blockSlot l (Sum.inl (false, j)))) =
      normGain (layerWeights (modernTheta A O d L w z) l) false := by
    funext j
    exact slotParam_vertexParams (ModernVertex.attNorm l) z _ ⟨j, rfl⟩
  rw [e1, modernIn_attNorm, hg]

theorem operate_attn (l : Fin L)
    (h : ¬ (modernProfile A O d L w ε cap).graph.IsInput (ModernVertex.attn l))
    (y : Fin n → (modernGraph d L).InSpace (ModernVertex.attn l)) (i : Fin n) :
    (modernProfile A O d L w ε cap).operate (ModernVertex.attn l) h y (z, ()) i =
      attentionMap (layerWeights (modernTheta A O d L w z) l) (y i ⟨ModernVertex.attNorm l, rfl⟩)
        ((Finset.univ.filter (fun j : Fin n => j ≤ i)).val.map
          fun j => (y j ⟨ModernVertex.attNorm l, rfl⟩, (j.val : ℤ) - (i.val : ℤ))) := by
  classical
  have hmask : Finset.univ.filter ((modernProfile A O d L w ε cap).mask (ModernVertex.attn l) n i) =
      Finset.univ.filter (fun j : Fin n => j ≤ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have e1 : (modernProfile A O d L w ε cap).operate (ModernVertex.attn l) h y (z, ()) i =
      attentionMap (fun b => slotParam A O d L w (ModernVertex.attn l) (fun k => z k.1)
          (blockSlot l b))
        (modernIn d L (ModernVertex.attn l) (y i))
        (((Finset.univ.filter ((modernProfile A O d L w ε cap).mask (ModernVertex.attn l) n i)).val.map
          fun j => (y j, (modernProfile A O d L w ε cap).posRule (ModernVertex.attn l) n i j)).map
            fun y' => (modernIn d L (ModernVertex.attn l) y'.1, y'.2)) := rfl
  have hcongr : ∀ b, IsAttnSlot b →
      slotParam A O d L w (ModernVertex.attn l) (fun k => z k.1) (blockSlot l b) =
        layerWeights (modernTheta A O d L w z) l b :=
    fun b hb => slotParam_vertexParams (ModernVertex.attn l) z _ ⟨b, hb, rfl⟩
  rw [e1, hmask, attentionMap_congr _ _ hcongr, modernIn_attn]
  refine congrArg (attentionMap _ _) ?_
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  exact Prod.ext (modernIn_attn l (y j)) rfl

theorem operate_attAdd (l : Fin L)
    (h : ¬ (modernProfile A O d L w ε cap).graph.IsInput (ModernVertex.attAdd l))
    (y : Fin n → (modernGraph d L).InSpace (ModernVertex.attAdd l)) (i : Fin n) :
    (modernProfile A O d L w ε cap).operate (ModernVertex.attAdd l) h y (z, ()) i =
      fun c => y i ⟨ModernVertex.stream l.castSucc, Or.inl rfl⟩ c +
        y i ⟨ModernVertex.attn l, Or.inr rfl⟩ c :=
  modernIn_attAdd l (y i)

theorem operate_ffNorm (l : Fin L)
    (h : ¬ (modernProfile A O d L w ε cap).graph.IsInput (ModernVertex.ffNorm l))
    (y : Fin n → (modernGraph d L).InSpace (ModernVertex.ffNorm l)) (i : Fin n) :
    (modernProfile A O d L w ε cap).operate (ModernVertex.ffNorm l) h y (z, ()) i =
      rmsNorm ε (normGain (layerWeights (modernTheta A O d L w z) l) true) 0
        (y i ⟨ModernVertex.attAdd l, rfl⟩) := by
  have e1 : (modernProfile A O d L w ε cap).operate (ModernVertex.ffNorm l) h y (z, ()) i =
      rmsNorm ε (fun j => slotParam A O d L w (ModernVertex.ffNorm l) (fun k => z k.1)
        (blockSlot l (Sum.inl (true, j)))) 0 (modernIn d L (ModernVertex.ffNorm l) (y i)) := rfl
  have hg : (fun j => slotParam A O d L w (ModernVertex.ffNorm l) (fun k => z k.1)
        (blockSlot l (Sum.inl (true, j)))) =
      normGain (layerWeights (modernTheta A O d L w z) l) true := by
    funext j
    exact slotParam_vertexParams (ModernVertex.ffNorm l) z _ ⟨j, rfl⟩
  rw [e1, modernIn_ffNorm, hg]

theorem operate_ffn (l : Fin L)
    (h : ¬ (modernProfile A O d L w ε cap).graph.IsInput (ModernVertex.ffn l))
    (y : Fin n → (modernGraph d L).InSpace (ModernVertex.ffn l)) (i : Fin n) :
    (modernProfile A O d L w ε cap).operate (ModernVertex.ffn l) h y (z, ()) i =
      swigluMap (layerWeights (modernTheta A O d L w z) l) (y i ⟨ModernVertex.ffNorm l, rfl⟩) := by
  have e1 : (modernProfile A O d L w ε cap).operate (ModernVertex.ffn l) h y (z, ()) i =
      swigluMap (fun b => slotParam A O d L w (ModernVertex.ffn l) (fun k => z k.1) (blockSlot l b))
        (modernIn d L (ModernVertex.ffn l) (y i)) := rfl
  have hcongr : ∀ b, IsFFSlot b →
      slotParam A O d L w (ModernVertex.ffn l) (fun k => z k.1) (blockSlot l b) =
        layerWeights (modernTheta A O d L w z) l b :=
    fun b hb => slotParam_vertexParams (ModernVertex.ffn l) z _ ⟨b, hb, rfl⟩
  rw [e1, modernIn_ffn, swigluMap_congr _ _ hcongr]

end Operate

/-! ### One layer of the profile -/

/-- A family `f` of values at the vertices of the profile (a function of the vertex and the position)
satisfies the equations of the operators of layer `l` and of the stream after it: the value at each of
these vertices is the operator of the vertex applied to the values of the family. The family of the
values of the graph (`ArchitectureProfile.value`) and the family of the values computed by a step
(`Division.valuesFrom`) both satisfy them. -/
structure LayerEqs {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (cap : ℕ)
    {n : ℕ} (z : Fin (modernParamCount A O d L w) → ℝ) (l : Fin L)
    (f : (v : (modernProfile A O d L w ε cap).graph.Vertex) → Fin n →
      (modernProfile A O d L w ε cap).graph.OutSpace v) : Prop where
  succ : f (ModernVertex.stream l.succ) =
    (modernProfile A O d L w ε cap).operate (ModernVertex.stream l.succ)
      (notInput_stream_succ (d := d) l) (fun j u => f u.1 j) (z, ())
  attNorm : f (ModernVertex.attNorm l) =
    (modernProfile A O d L w ε cap).operate (ModernVertex.attNorm l)
      (notInput_attNorm (d := d) l) (fun j u => f u.1 j) (z, ())
  attn : f (ModernVertex.attn l) =
    (modernProfile A O d L w ε cap).operate (ModernVertex.attn l)
      (notInput_attn (d := d) l) (fun j u => f u.1 j) (z, ())
  attAdd : f (ModernVertex.attAdd l) =
    (modernProfile A O d L w ε cap).operate (ModernVertex.attAdd l)
      (notInput_attAdd (d := d) l) (fun j u => f u.1 j) (z, ())
  ffNorm : f (ModernVertex.ffNorm l) =
    (modernProfile A O d L w ε cap).operate (ModernVertex.ffNorm l)
      (notInput_ffNorm (d := d) l) (fun j u => f u.1 j) (z, ())
  ffn : f (ModernVertex.ffn l) =
    (modernProfile A O d L w ε cap).operate (ModernVertex.ffn l)
      (notInput_ffn (d := d) l) (fun j u => f u.1 j) (z, ())

section Layer
variable {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (cap : ℕ)
  {n : ℕ} (z : Fin (modernParamCount A O d L w) → ℝ) (l : Fin L)
  (f : (v : (modernProfile A O d L w ε cap).graph.Vertex) → Fin n →
    (modernProfile A O d L w ε cap).graph.OutSpace v)

/-- The values of the graph satisfy the equations of every layer. -/
theorem LayerEqs.ofValue (a : Fin n → A) :
    LayerEqs ε cap z l ((modernProfile A O d L w ε cap).value a (z, ())) :=
  ⟨ArchitectureProfile.value_operate (σ := modernProfile A O d L w ε cap) a (z, ()) _
      (notInput_stream_succ (d := d) l),
    ArchitectureProfile.value_operate (σ := modernProfile A O d L w ε cap) a (z, ()) _
      (notInput_attNorm (d := d) l),
    ArchitectureProfile.value_operate (σ := modernProfile A O d L w ε cap) a (z, ()) _
      (notInput_attn (d := d) l),
    ArchitectureProfile.value_operate (σ := modernProfile A O d L w ε cap) a (z, ()) _
      (notInput_attAdd (d := d) l),
    ArchitectureProfile.value_operate (σ := modernProfile A O d L w ε cap) a (z, ()) _
      (notInput_ffNorm (d := d) l),
    ArchitectureProfile.value_operate (σ := modernProfile A O d L w ε cap) a (z, ()) _
      (notInput_ffn (d := d) l)⟩

variable {ε cap z l f}

theorem LayerEqs.succ_eq (hf : LayerEqs ε cap z l f) (i : Fin n) :
    f (ModernVertex.stream l.succ) i =
      fun c => f (ModernVertex.attAdd l) i c + f (ModernVertex.ffn l) i c := by
  rw [hf.succ]
  exact operate_stream_succ ε cap z l (notInput_stream_succ (d := d) l) (fun j u => f u.1 j) i

theorem LayerEqs.attNorm_eq (hf : LayerEqs ε cap z l f) (i : Fin n) :
    f (ModernVertex.attNorm l) i =
      rmsNorm ε (normGain (layerWeights (modernTheta A O d L w z) l) false) 0
        (f (ModernVertex.stream l.castSucc) i) := by
  rw [hf.attNorm]
  exact operate_attNorm ε cap z l (notInput_attNorm (d := d) l) (fun j u => f u.1 j) i

theorem LayerEqs.attn_eq (hf : LayerEqs ε cap z l f) (i : Fin n) :
    f (ModernVertex.attn l) i =
      attentionMap (layerWeights (modernTheta A O d L w z) l) (f (ModernVertex.attNorm l) i)
        ((Finset.univ.filter (fun j : Fin n => j ≤ i)).val.map
          fun j => (f (ModernVertex.attNorm l) j, (j.val : ℤ) - (i.val : ℤ))) := by
  rw [hf.attn]
  exact operate_attn ε cap z l (notInput_attn (d := d) l) (fun j u => f u.1 j) i

theorem LayerEqs.attAdd_eq (hf : LayerEqs ε cap z l f) (i : Fin n) :
    f (ModernVertex.attAdd l) i =
      fun c => f (ModernVertex.stream l.castSucc) i c + f (ModernVertex.attn l) i c := by
  rw [hf.attAdd]
  exact operate_attAdd ε cap z l (notInput_attAdd (d := d) l) (fun j u => f u.1 j) i

theorem LayerEqs.ffNorm_eq (hf : LayerEqs ε cap z l f) (i : Fin n) :
    f (ModernVertex.ffNorm l) i =
      rmsNorm ε (normGain (layerWeights (modernTheta A O d L w z) l) true) 0
        (f (ModernVertex.attAdd l) i) := by
  rw [hf.ffNorm]
  exact operate_ffNorm ε cap z l (notInput_ffNorm (d := d) l) (fun j u => f u.1 j) i

theorem LayerEqs.ffn_eq (hf : LayerEqs ε cap z l f) (i : Fin n) :
    f (ModernVertex.ffn l) i =
      swigluMap (layerWeights (modernTheta A O d L w z) l) (f (ModernVertex.ffNorm l) i) := by
  rw [hf.ffn]
  exact operate_ffn ε cap z l (notInput_ffn (d := d) l) (fun j u => f u.1 j) i

/-- One layer of the profile: if the values of the stream before layer `l` are the positions of the
stream `x`, then the values of the stream after the layer are the block `l` of the library applied to
`x`. -/
theorem LayerEqs.value_layer (hf : LayerEqs ε cap z l f) (he : 0 < ε) (x : State (d + 1))
    (hx : ∀ j : Fin n, f (ModernVertex.stream l.castSucc) j = x j.val) (i : Fin n) :
    f (ModernVertex.stream l.succ) i =
      DenseDecoder.blockEval (blockOf ε he (layerWeights (modernTheta A O d L w z) l)) x i.val := by
  have hN : ∀ j : Fin n, f (ModernVertex.attNorm l) j =
      evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he) (x j.val) := by
    intro j
    rw [hf.attNorm_eq j, hx j, rmsNorm_eq_rms ε he]
  have hA : ∀ j : Fin n, f (ModernVertex.attn l) j =
      headEval (headOf (layerWeights (modernTheta A O d L w z) l))
        (fun m => evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he)
          (x m)) j.val := by
    intro j
    rw [hf.attn_eq j]
    simp only [hN]
    exact attentionMap_eq_headEval (layerWeights (modernTheta A O d L w z) l)
      (fun m : Fin n => evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he)
        (x m.val))
      (fun m => evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he) (x m))
      (fun m => rfl) j
  have hAdd : ∀ j : Fin n, f (ModernVertex.attAdd l) j =
      fun c => x j.val c +
        headEval (headOf (layerWeights (modernTheta A O d L w z) l))
          (fun m => evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he)
            (x m)) j.val c := by
    intro j
    rw [hf.attAdd_eq j, hx j, hA j]
    rfl
  have hF : ∀ j : Fin n, f (ModernVertex.ffNorm l) j =
      evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) true) ε he)
        (fun c => x j.val c +
          headEval (headOf (layerWeights (modernTheta A O d L w z) l))
            (fun m => evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he)
              (x m)) j.val c) := by
    intro j
    rw [hf.ffNorm_eq j, hAdd j, rmsNorm_eq_rms ε he]
  have hFF : ∀ j : Fin n, f (ModernVertex.ffn l) j =
      evalMap (ffOf (layerWeights (modernTheta A O d L w z) l))
        (evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) true) ε he)
          (fun c => x j.val c +
            headEval (headOf (layerWeights (modernTheta A O d L w z) l))
              (fun m => evalMap (rms (normGain (layerWeights (modernTheta A O d L w z) l) false) ε he)
                (x m)) j.val c)) := by
    intro j
    rw [hf.ffn_eq j, hF j, swigluMap_eq]
  rw [hf.succ_eq i, hAdd i, hFF i]
  exact (blockEval_blockOf ε he (layerWeights (modernTheta A O d L w z) l) x i.val).symm

end Layer

/-! ### The values of the streams and the output -/

section Values
variable {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (cap : ℕ)
  {n : ℕ} (z : Fin (modernParamCount A O d L w) → ℝ)

/-- The value of the residual stream after `k` layers is the state of the library model after `k`
blocks, at every position. -/
theorem value_stream (he : 0 < ε) (a : Fin n → A) (s : ℕ → A) (hs : ∀ j : Fin n, s j.val = a j)
    (k : Fin (L + 1)) (i : Fin n) :
    (modernProfile A O d L w ε cap).value a (z, ()) (ModernVertex.stream k) i =
      DenseDecoder.states (modelOf ε he (modernTheta A O d L w z)) s k.val i.val := by
  induction k using Fin.induction generalizing i with
  | zero =>
    rw [value_stream_zero ε cap z a i]
    funext c
    change embeddingOf (modernTheta A O d L w z) (a i) c =
      embeddingOf (modernTheta A O d L w z) (s i.val) c + 0
    rw [hs i, add_zero]
  | succ l ih =>
    rw [(LayerEqs.ofValue ε cap z l a).value_layer he
      (DenseDecoder.states (modelOf ε he (modernTheta A O d L w z)) s (l.castSucc : Fin (L + 1)).val)
      (fun j => ih j) i, states_succ_modelOf ε he (modernTheta A O d L w z) s l]

/-- The output readout of the profile, applied to the last stream `y` at one position, is the readout
of the library model: the output matrix applied to the normalization with the final gain. -/
theorem modernReadout_eq (he : 0 < ε)
    (y : Fin n → (u : ({ModernVertex.stream (Fin.last L)} : Set (ModernVertex L))) →
      (modernGraph d L).OutSpace u.1) (i : Fin n) (b : O) :
    modernReadout A O d L w ε n y (fun k => z k.1) i b =
      evalMap (readoutOf ε he (modernTheta A O d L w z))
        (y i ⟨ModernVertex.stream (Fin.last L), rfl⟩) b := by
  have e1 : modernReadout A O d L w ε n y (fun k => z k.1) i b =
      ∑ j, readoutParam A O d L w (fun k => z k.1) (Sum.inr (Sum.inl (b, j))) *
        rmsNorm ε (fun j' => readoutParam A O d L w (fun k => z k.1)
          (Sum.inr (Sum.inr (Sum.inl j')))) 0 (y i ⟨ModernVertex.stream (Fin.last L), rfl⟩) j :=
    rfl
  have e3 : ∀ y : V (d + 1), evalMap (readoutOf ε he (modernTheta A O d L w z)) y b =
      ∑ j, outputMatrix (modernTheta A O d L w z) b j *
        evalMap (rms (finalGain (modernTheta A O d L w z)) ε he) y j := by
    intro y
    show evalMap (affine (outputMatrix (modernTheta A O d L w z)) (fun _ => 0))
      (evalMap (rms (finalGain (modernTheta A O d L w z)) ε he) y) b = _
    rw [affine_eval, zero_add]
  have hg : (fun j' => readoutParam A O d L w (fun k => z k.1) (Sum.inr (Sum.inr (Sum.inl j')))) =
      finalGain (modernTheta A O d L w z) := by
    funext j'
    exact readoutParam_vertexParams z _ (Or.inr ⟨j', rfl⟩)
  rw [e1, e3, hg]
  apply Finset.sum_congr rfl
  intro j _
  rw [rmsNorm_eq_rms ε he]
  congr 1
  exact readoutParam_vertexParams z _ (Or.inl ⟨b, j, rfl⟩)

/-- The output of the profile is the logits of the library model. -/
theorem output_eq (he : 0 < ε) (a : Fin n → A) (s : ℕ → A) (hs : ∀ j : Fin n, s j.val = a j)
    (i : Fin n) (b : O) :
    (modernProfile A O d L w ε cap).output a (z, ()) i b =
      DenseDecoder.logits (modelOf ε he (modernTheta A O d L w z)) s i.val b := by
  have hv : (modernProfile A O d L w ε cap).value a (z, ()) (ModernVertex.stream (Fin.last L)) i =
      DenseDecoder.states (modelOf ε he (modernTheta A O d L w z)) s L i.val :=
    value_stream ε cap z he a s hs (Fin.last L) i
  have e1 : (modernProfile A O d L w ε cap).output a (z, ()) i b =
      modernReadout A O d L w ε n
        (fun j u => (modernProfile A O d L w ε cap).value a (z, ()) u.1 j) (fun k => z k.1) i b := rfl
  rw [e1, modernReadout_eq ε z he]
  exact congrArg (fun y => evalMap (readoutOf ε he (modernTheta A O d L w z)) y b) hv

/-- Every text of length between `1` and the maximal length is admissible, for every point of the
parameter space: all the operators are defined everywhere. -/
theorem modernProfile_admissible (a : Fin n → A) (hn : 1 ≤ n) (hc : n ≤ cap) :
    (modernProfile A O d L w ε cap).Admissible a (z, ()) :=
  ⟨hn, hc, Set.mem_univ _, fun v h i => Set.mem_univ _,
    fun v h i => by cases v <;> exact Set.mem_univ _⟩

end Values

/-! ### Positional homogeneity of the profile -/

theorem ModernVertex.mask_causal {L : ℕ} (v : ModernVertex L) (n : ℕ) (i j : Fin n)
    (h : ModernVertex.mask v n i j) : j ≤ i := by
  cases v <;> first | exact h | exact False.elim h

theorem ModernVertex.mask_translation {L : ℕ} (v : ModernVertex L) :
    ∃ M : ℤ → Prop, ∀ (n : ℕ) (i j : Fin n),
      ModernVertex.mask v n i j ↔ M ((j.val : ℤ) - (i.val : ℤ)) := by
  cases v with
  | attn l =>
    refine ⟨fun δ => δ ≤ 0, fun n i j => ?_⟩
    show j ≤ i ↔ ((j.val : ℤ) - (i.val : ℤ)) ≤ 0
    rw [Fin.le_def]
    omega
  | _ => exact ⟨fun _ => False, fun _ _ _ => Iff.rfl⟩

/-- The profile is positionally homogeneous: the positional datum is the difference `j - i`, the masks
are causal and depend only on the difference, and the output readout acts at every position in the same
way. -/
theorem modernProfile_homogeneous (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ)
    (ε : ℝ) (cap : ℕ) : (modernProfile A O d L w ε cap).PositionallyHomogeneous := by
  refine ⟨fun v => ⟨fun δ => δ, fun n i j => rfl⟩, fun v => ⟨?_, ?_⟩, ?_⟩
  · exact fun n i j h => ModernVertex.mask_causal v n i j h
  · exact ModernVertex.mask_translation v
  · refine ⟨O → ℝ, fun n => Equiv.refl _,
      fun y p x => modernReadout A O d L w ε 1 (fun _ => y) p 0, ?_⟩
    intro n y p x
    funext i
    rfl

end
end LTIntRelease.LTInt.Ch1
