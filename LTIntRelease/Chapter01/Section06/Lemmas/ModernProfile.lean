/- Helper definitions for Section 1.6, Theorem 97 (the realization bridge): the profile of the paragraph
"A concrete realization profile" as an architecture profile in the sense of Definition 1
(`modernProfile`), its division into steps (Definition 3), and the formulas of its operators. The
agreement of the profile with the library model of the dense decoder is in
`Section06/Lemmas/ModernProfileValues.lean`. -/
import LTIntRelease.Chapter01.Section01.Lemmas
import LTIntRelease.Chapter01.Section02.Definitions
import LTIntRelease.Chapter01.Section06.Lemmas.Profile

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11.ParameterProfile

/-! ### The vertices and the graph -/

/-- The vertices of the computation graph of the concrete profile with `L` layers. `stream k` is the
residual stream after `k` layers: `stream 0` reads the text (the token embedding) and `stream (l + 1)`
is the sum of the stream after the attention sublayer and the output of the fully connected part of
layer `l`. Layer `l` consists of the RMS normalization before attention (`attNorm l`), the attention
head (`attn l`), the residual sum after attention (`attAdd l`), the RMS normalization before the fully
connected part (`ffNorm l`) and the SwiGLU fully connected part (`ffn l`). -/
inductive ModernVertex (L : ℕ) : Type
  | stream (k : Fin (L + 1))
  | attNorm (l : Fin L)
  | attn (l : Fin L)
  | attAdd (l : Fin L)
  | ffNorm (l : Fin L)
  | ffn (l : Fin L)
  deriving DecidableEq, Fintype

namespace ModernVertex
variable {L : ℕ}

/-- A number that increases along every edge; it shows that the graph is acyclic. -/
def rank : ModernVertex L → ℕ
  | stream k => 6 * k.val
  | attNorm l => 6 * l.val + 1
  | attn l => 6 * l.val + 2
  | attAdd l => 6 * l.val + 3
  | ffNorm l => 6 * l.val + 4
  | ffn l => 6 * l.val + 5

/-- The edges: `u.edge v` says that the value computed at `u` is passed to `v`. The stream reaches the
normalization and the residual sum of the attention sublayer (so the stream bypasses the head), the
stream after the attention sublayer reaches the normalization and the residual sum of the fully
connected part (so it bypasses this part too). -/
def edge (u : ModernVertex L) : ModernVertex L → Prop
  | stream k => ∃ l : Fin L, k = l.succ ∧ (u = attAdd l ∨ u = ffn l)
  | attNorm l => u = stream l.castSucc
  | attn l => u = attNorm l
  | attAdd l => u = stream l.castSucc ∨ u = attn l
  | ffNorm l => u = attAdd l
  | ffn l => u = ffNorm l

theorem rank_lt {u v : ModernVertex L} (h : u.edge v) : u.rank < v.rank := by
  cases v with
  | stream k =>
    obtain ⟨l, rfl, h | h⟩ := h <;> subst h <;> simp [rank] <;> omega
  | attNorm l => subst h; simp [rank]
  | attn l => subst h; simp [rank]
  | attAdd l =>
    rcases h with h | h <;> subst h <;> simp [rank]
  | ffNorm l => subst h; simp [rank]
  | ffn l => subst h; simp [rank]

theorem transGen_rank_lt {u v : ModernVertex L} (h : Relation.TransGen (edge (L := L)) u v) :
    u.rank < v.rank := by
  induction h with
  | single h => exact rank_lt h
  | tail _ h ih => exact ih.trans (rank_lt h)

/-- The mask of a vertex: the attention vertices are masked causally (position `i` reads the positions
`j ≤ i`), the other vertices read only their own argument. -/
def mask : ModernVertex L → (n : ℕ) → Fin n → Fin n → Prop
  | attn _, _, i, j => j ≤ i
  | _, _, _, _ => False

/-- The division of the computation into `L` steps: the stage of the stream after `k` layers is `k`,
and the vertices of layer `l` are computed in step `l`, that is, at stage `l + 1`. -/
def stage : ModernVertex L → ℕ
  | stream k => k.val
  | attNorm l => l.val + 1
  | attn l => l.val + 1
  | attAdd l => l.val + 1
  | ffNorm l => l.val + 1
  | ffn l => l.val + 1

theorem stage_le (v : ModernVertex L) : v.stage ≤ L := by
  cases v with
  | stream k => simp [stage]; omega
  | attNorm l => simp [stage]; omega
  | attn l => simp [stage]; omega
  | attAdd l => simp [stage]; omega
  | ffNorm l => simp [stage]; omega
  | ffn l => simp [stage]; omega

theorem stage_mono {u v : ModernVertex L} (h : u.edge v) : u.stage ≤ v.stage := by
  cases v with
  | stream k =>
    obtain ⟨l, rfl, h | h⟩ := h <;> subst h <;> simp [stage]
  | attNorm l => subst h; simp [stage]
  | attn l => subst h; simp [stage]
  | attAdd l =>
    rcases h with h | h <;> subst h <;> simp [stage]
  | ffNorm l => subst h; simp [stage]
  | ffn l => subst h; simp [stage]

end ModernVertex

/-- The computation graph of the concrete profile with the signal dimension `d` (the width of every
interface is `d + 1`) and `L` layers. The only input vertex is the token embedding `stream 0`. -/
def modernGraph (d L : ℕ) : ComputationGraph where
  Vertex := ModernVertex L
  edge := ModernVertex.edge
  acyclic := fun v h => by
    have := ModernVertex.transGen_rank_lt h
    omega
  outDim := fun _ => d + 1
  IsInput := fun v => v = ModernVertex.stream 0
  input_source := fun u v h hv => by
    subst hv
    obtain ⟨l, hk, _⟩ := h
    exact Fin.succ_ne_zero l hk.symm

/-! ### The parameters -/

section Parameters
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ)

/-- The number `P_σ` of the independent real parameters: the embedding matrix, the output matrix, the
gain of the final normalization and the parameters of the blocks (`Slot` in `Support`). -/
abbrev modernParamCount : ℕ := Fintype.card (Slot A O d L w)

/-- The numbering of the slots of the parameters by the coordinates of `ℝ^{P_σ}`. -/
def slotEquiv : Slot A O d L w ≃ Fin (modernParamCount A O d L w) :=
  Fintype.equivFinOfCardEq rfl

/-- The point of the parameter space of the library (`Theta`) with the coordinates `θ`. -/
def modernTheta (θ : Fin (modernParamCount A O d L w) → ℝ) : Theta A O d L w :=
  fun s => θ (slotEquiv A O d L w s)

/-- The coordinates of a point of the parameter space of the library. -/
def modernParam (θ : Theta A O d L w) : Fin (modernParamCount A O d L w) → ℝ :=
  fun k => θ ((slotEquiv A O d L w).symm k)

end Parameters

section Slots
variable {A O : Type} {d L : ℕ} {w : Fin L → ℕ}

/-- The slot of the parameter `b` of the block of layer `l`. -/
abbrev blockSlot (l : Fin L) (b : BlockSlot d (w l)) : Slot A O d L w :=
  Sum.inr (Sum.inr (Sum.inr ⟨l, b⟩))

/-- The slots of a block that the attention head uses: the query, key, value and output matrices. -/
def IsAttnSlot {d w : ℕ} : BlockSlot d w → Prop
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => True
  | _ => False

/-- The slots of a block that the SwiGLU fully connected part uses: the gate, up and down matrices. -/
def IsFFSlot {d w : ℕ} : BlockSlot d w → Prop
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => True
  | _ => False

variable (A O d L w)

/-- The slots that a vertex uses. The input vertex uses the embedding matrix, the normalizations use
their gains, the head uses its four matrices, the fully connected part uses its three matrices, and the
residual sums use no parameters. Every slot is used by exactly one vertex or by the readout, so
nothing is shared. -/
def modernSlots [Fintype A] [Fintype O] : ModernVertex L → Set (Slot A O d L w)
  | .stream k => {s | k = 0 ∧ ∃ (a : A) (j : Fin (d + 1)), s = Sum.inl (a, j)}
  | .attNorm l => {s | ∃ j : Fin (d + 1), s = blockSlot l (Sum.inl (false, j))}
  | .attn l => {s | ∃ b : BlockSlot d (w l), IsAttnSlot b ∧ s = blockSlot l b}
  | .attAdd _ => ∅
  | .ffNorm l => {s | ∃ j : Fin (d + 1), s = blockSlot l (Sum.inl (true, j))}
  | .ffn l => {s | ∃ b : BlockSlot d (w l), IsFFSlot b ∧ s = blockSlot l b}

/-- The coordinates of `ℝ^{P_σ}` that a vertex uses. -/
def modernParamUse [Fintype A] [Fintype O] (v : ModernVertex L) :
    Set (Fin (modernParamCount A O d L w)) :=
  slotEquiv A O d L w '' modernSlots A O d L w v

/-- The slots that the output readout uses: the output matrix and the gain of the final normalization. -/
def modernReadoutSlots [Fintype A] [Fintype O] : Set (Slot A O d L w) :=
  {s | (∃ (b : O) (j : Fin (d + 1)), s = Sum.inr (Sum.inl (b, j))) ∨
    ∃ j : Fin (d + 1), s = Sum.inr (Sum.inr (Sum.inl j))}

open scoped Classical in
/-- The value of the parameter in the slot `s`, when the vertex `v` is given the parameters `p` that it
uses (`0` for a slot that the vertex does not use). -/
def slotParam [Fintype A] [Fintype O] (v : ModernVertex L)
    (p : modernParamUse A O d L w v → ℝ) (s : Slot A O d L w) : ℝ :=
  if h : slotEquiv A O d L w s ∈ modernParamUse A O d L w v then p ⟨_, h⟩ else 0

open scoped Classical in
/-- The same for the output readout. -/
def readoutParam [Fintype A] [Fintype O]
    (p : (slotEquiv A O d L w '' modernReadoutSlots A O d L w) → ℝ) (s : Slot A O d L w) : ℝ :=
  if h : slotEquiv A O d L w s ∈ slotEquiv A O d L w '' modernReadoutSlots A O d L w then
    p ⟨_, h⟩ else 0

end Slots

/-! ### The formulas of the operators -/

section Formulas
variable {d w : ℕ}

/-- The score of a query `q` and a key `k` of one head (the dimension of the queries and keys is `2`)
at the relative position `δ = j - i`: the scalar product of the query and the key rotated by the angle
`δ` (RoPE acts only in the queries and the keys), divided by `√2`. -/
def ropeScore (q k : Fin 2 → ℝ) (δ : ℤ) : ℝ :=
  (1 / Real.sqrt 2) *
    ((q 0 * k 0 + q 1 * k 1) * Real.cos (δ : ℝ) + (q 1 * k 0 - q 0 * k 1) * Real.sin (δ : ℝ))

/-- The query of the head from the normalized state `h` of the position. -/
def attnQuery (p : BlockSlot d w → ℝ) (h : Fin (d + 1) → ℝ) : Fin 2 → ℝ :=
  fun a => ∑ j, queryKey p false a j * h j

/-- The key of the head from the normalized state `h` of a position. -/
def attnKey (p : BlockSlot d w → ℝ) (h : Fin (d + 1) → ℝ) : Fin 2 → ℝ :=
  fun a => ∑ j, queryKey p true a j * h j

/-- The value of the head from the normalized state `h` of a position. -/
def attnValue (p : BlockSlot d w → ℝ) (h : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun c => ∑ j, valueMatrix p c j * h j

/-- The exponential weight `exp (s_ij)` of a read argument `y = (h_j, j - i)` for the query `h_i`. -/
def attnWeight (p : BlockSlot d w → ℝ) (hi : Fin (d + 1) → ℝ) (y : (Fin (d + 1) → ℝ) × ℤ) : ℝ :=
  Real.exp (ropeScore (attnQuery p hi) (attnKey p y.1) y.2)

/-- The softmax aggregate `Z_i = ∑_j (exp s_ij / ∑_k exp s_ik) v_j` of the values of the read arguments
`S` (Definition 13, softmax; `attentionMap_eq_aggregate`), taken in the coordinate `c`. -/
def attnAggregate (p : BlockSlot d w → ℝ) (hi : Fin (d + 1) → ℝ)
    (S : Multiset ((Fin (d + 1) → ℝ) × ℤ)) (c : Fin d) : ℝ :=
  (S.map fun y => attnWeight p hi y / (S.map (attnWeight p hi)).sum * attnValue p y.1 c).sum

/-- The output of the attention head at a position with the normalized state `hi`, when the arguments
read under the mask are `S` (each with its relative position): the output matrix applied to the softmax
aggregate of the values. -/
def attentionMap (p : BlockSlot d w → ℝ) (hi : Fin (d + 1) → ℝ)
    (S : Multiset ((Fin (d + 1) → ℝ) × ℤ)) : Fin (d + 1) → ℝ :=
  fun j => ∑ c, outMatrix p j c * attnAggregate p hi S c

/-- The SiLU function `t / (1 + exp (-t))`. -/
def siluFun (t : ℝ) : ℝ := t / (1 + Real.exp (-t))

/-- The SwiGLU fully connected part with the hidden width `w`: `down (silu (gate x) ⊙ up x)`. -/
def swigluMap (p : BlockSlot d w → ℝ) (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun c => ∑ a : Fin w, downMatrix p c a *
    (siluFun (∑ j, gateUp p false a j * x j) * ∑ j, gateUp p true a j * x j)

end Formulas

/-! ### The operators and the profile -/

section Profile
variable (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) (ε : ℝ)

open scoped Classical in
/-- The value received by a vertex: the sum of the values of its predecessors. A vertex with one
predecessor receives its value; the residual sums receive the stream and the output of a sublayer. -/
def modernIn (v : ModernVertex L) (y : (modernGraph d L).InSpace v) : Fin (d + 1) → ℝ :=
  fun j => ∑ u : {u // (modernGraph d L).edge u v}, y u j

/-- The operator of the input vertex: the token embedding, the row of the embedding matrix of the token. -/
def modernEmbedding (v : ModernVertex L) :
    OperatorType A ℤ (modernParamUse A O d L w v → ℝ) Unit ((modernGraph d L).OutSpace v) where
  map := fun x _ p _ => fun j => slotParam A O d L w v p (Sum.inl (x.1, j))
  dom := Set.univ
  map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h

/-- The operators of the vertices that receive values. The normalizations are RMSNorm (Definition 19)
with the gains of the parameters and zero shifts, the attention head is the softmax aggregate
(Definition 13) with RoPE in the queries and the keys, the fully connected part is SwiGLU, and the
residual sums add the values they receive. All operators are defined everywhere. -/
def modernOperator (v : ModernVertex L) :
    OperatorType ((modernGraph d L).InSpace v) ℤ (modernParamUse A O d L w v → ℝ) Unit
      ((modernGraph d L).OutSpace v) :=
  match v with
  | .stream k =>
    { map := fun x _ _ _ => modernIn d L (.stream k) x.1
      dom := Set.univ
      map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h }
  | .attNorm l =>
    { map := fun x _ p _ =>
        rmsNorm ε (fun j => slotParam A O d L w (.attNorm l) p (blockSlot l (Sum.inl (false, j)))) 0
          (modernIn d L (.attNorm l) x.1)
      dom := Set.univ
      map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h }
  | .attn l =>
    { map := fun x S p _ =>
        attentionMap (fun b => slotParam A O d L w (.attn l) p (blockSlot l b))
          (modernIn d L (.attn l) x.1) (S.map fun y => (modernIn d L (.attn l) y.1, y.2))
      dom := Set.univ
      map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h }
  | .attAdd l =>
    { map := fun x _ _ _ => modernIn d L (.attAdd l) x.1
      dom := Set.univ
      map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h }
  | .ffNorm l =>
    { map := fun x _ p _ =>
        rmsNorm ε (fun j => slotParam A O d L w (.ffNorm l) p (blockSlot l (Sum.inl (true, j)))) 0
          (modernIn d L (.ffNorm l) x.1)
      dom := Set.univ
      map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h }
  | .ffn l =>
    { map := fun x _ p _ =>
        swigluMap (fun b => slotParam A O d L w (.ffn l) p (blockSlot l b))
          (modernIn d L (.ffn l) x.1)
      dom := Set.univ
      map_undefined := fun _ _ _ _ h => absurd (Set.mem_univ _) h }

/-- The output readout: the final RMSNorm of the last stream with its own gain, followed by the
independent linear output matrix (not tied to the embedding). It gives the output score of every
symbol at every position. -/
def modernReadout (n : ℕ)
    (y : Fin n → (u : ({ModernVertex.stream (Fin.last L)} : Set (ModernVertex L))) →
      (modernGraph d L).OutSpace u.1)
    (p : (slotEquiv A O d L w '' modernReadoutSlots A O d L w) → ℝ) : Fin n → O → ℝ :=
  fun i b => ∑ j, readoutParam A O d L w p (Sum.inr (Sum.inl (b, j))) *
    rmsNorm ε (fun j' => readoutParam A O d L w p (Sum.inr (Sum.inr (Sum.inl j')))) 0
      (y i ⟨ModernVertex.stream (Fin.last L), rfl⟩) j

/-- The profile of the paragraph "A concrete realization profile", as an architecture profile
(Definition 1): RMSNorm before the attention and before the fully connected part with the fixed
`ε`, a SwiGLU fully connected part, residual connections, the full causal mask `j ≤ i`, a fixed
RoPE only in the queries and the keys (the positional datum is the difference `j - i`; there are no
absolute positional features), and an independent output readout (the final RMSNorm and an output
matrix that is not tied to the embedding). The maximal context length is `cap`, `Θ_σ` is the whole
space `ℝ^{P_σ}`, and there are no external data. The alphabet of the tokens is `A`, the alphabet of the
outputs is `O`, the signal dimension is `d` (the width of the interfaces is `d + 1`), the number of
layers is `L` and `w l` is the hidden width of the fully connected part of layer `l`. -/
def modernProfile (cap : ℕ) : ArchitectureProfile where
  Token := A
  maxLength := cap
  graph := modernGraph d L
  mask := fun v n i j => ModernVertex.mask v n i j
  Pos := fun _ => ℤ
  posRule := fun _ _ i j => (j.val : ℤ) - i.val
  paramCount := modernParamCount A O d L w
  paramUse := fun v => modernParamUse A O d L w v
  Theta := Set.univ
  Ext := Unit
  inputType := fun v _ => modernEmbedding A O d L w v
  opType := fun v _ => modernOperator A O d L w ε v
  readout := {ModernVertex.stream (Fin.last L)}
  Output := fun n => Fin n → O → ℝ
  readoutUse := slotEquiv A O d L w '' modernReadoutSlots A O d L w
  readoutMap := fun n y p _ => modernReadout A O d L w ε n y p

/-- The division of the instance of the profile into `L` steps, one for each layer (Definition 3):
the token embedding is computed by the input map, the vertices of layer `l` are computed in step `l`,
and the output readout reads the last stream. -/
def modernDivision (cap : ℕ) : Division (modernProfile A O d L w ε cap) where
  numSteps := L
  stage := fun v => ModernVertex.stage (v : ModernVertex L)
  stage_le := fun v => ModernVertex.stage_le v
  stage_mono := fun u v h => ModernVertex.stage_mono h
  stage_input := fun v hv => by
    have hv' : v = ModernVertex.stream 0 := hv
    subst hv'
    rfl

end Profile

end
end LTIntRelease.LTInt.Ch1
