/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Theorem 97. -/
import LTIntRelease.Support.LTabs.A11.Resources
import LTIntRelease.Support.LTabs.A11.ProfileRestriction

namespace LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section
open scoped BigOperators
open LTIntRelease.Literature.ModernCausal
open DenseHeads DenseDecoder LocalMaps AnchorSimulation ReferenceBlocks

-- d denotes the number of signal registers; the physical width is d+1.
-- Each scalar matrix/gain entry, including a zero at the witness, is an
-- independent coordinate. Epsilon, RoPE, causal mask and wiring are fixed.
abbrev BlockSlot (d w : ℕ) :=
  (Bool × Fin (d+1)) ⊕
  ((Bool × Fin 2 × Fin (d+1)) ⊕
  ((Fin d × Fin (d+1)) ⊕
  ((Fin (d+1) × Fin d) ⊕
  ((Bool × Fin w × Fin (d+1)) ⊕ (Fin (d+1) × Fin w)))))

abbrev Slot (A O : Type*) (d L : ℕ) (w : Fin L → ℕ) :=
  (A × Fin (d+1)) ⊕
  ((O × Fin (d+1)) ⊕
  (Fin (d+1) ⊕ (Σ l : Fin L, BlockSlot d (w l))))

abbrev Theta (A O : Type*) (d L : ℕ) (w : Fin L → ℕ) :=
  Slot A O d L w → ℝ

theorem theta_finite (A O : Type*) [Fintype A] [Fintype O]
    (d L : ℕ) (w : Fin L → ℕ) :
    FiniteDimensional ℝ (Theta A O d L w) := inferInstance

theorem blockSlot_card (d w : ℕ) :
    Fintype.card (BlockSlot d w) = (d+1)*(6+2*d+3*w) := by
  simp only [BlockSlot,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

theorem slot_card (A O : Type*) [Fintype A] [Fintype O]
    (d L : ℕ) (w : Fin L → ℕ) :
    Fintype.card (Slot A O d L w) =
      (d+1)*Fintype.card A+(d+1)*Fintype.card O+(d+1)+
        ∑ l : Fin L,(d+1)*(6+2*d+3*w l) := by
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Fintype.card_sigma]
  simp_rw [blockSlot_card]
  ring

-- Accessors retain the independently variable named physical interfaces.
def normGain {d w : ℕ} (p : BlockSlot d w → ℝ) (which : Bool) :
    Fin (d+1) → ℝ := fun j => p (.inl (which,j))
def queryKey {d w : ℕ} (p : BlockSlot d w → ℝ) (which : Bool) :
    Fin 2 → Fin (d+1) → ℝ := fun a j => p (.inr (.inl (which,a,j)))
def valueMatrix {d w : ℕ} (p : BlockSlot d w → ℝ) :
    Fin d → Fin (d+1) → ℝ := fun a j => p (.inr (.inr (.inl (a,j))))
def outMatrix {d w : ℕ} (p : BlockSlot d w → ℝ) :
    Fin (d+1) → Fin d → ℝ := fun j a => p (.inr (.inr (.inr (.inl (j,a)))))
def gateUp {d w : ℕ} (p : BlockSlot d w → ℝ) (which : Bool) :
    Fin w → Fin (d+1) → ℝ :=
  fun a j => p (.inr (.inr (.inr (.inr (.inl (which,a,j))))))
def downMatrix {d w : ℕ} (p : BlockSlot d w → ℝ) :
    Fin (d+1) → Fin w → ℝ :=
  fun j a => p (.inr (.inr (.inr (.inr (.inr (j,a))))))

def headOf {d w : ℕ} (p : BlockSlot d w → ℝ) : Head (d+1) :=
  affineHead (d+1) 2 d (by decide) (queryKey p false) (queryKey p true)
    (fun _=>0) (fun _=>0) (valueMatrix p) (fun _=>0) (outMatrix p)
    (rope 2 (fun _=>true) (fun _=>1)) (rope 2 (fun _=>true) (fun _=>1)) zeroBias

def ffOf {d w : ℕ} (p : BlockSlot d w → ℝ) :
    LocalMap (Fin (d+1)) (Fin (d+1)) :=
  swiglu (affine (gateUp p false) (fun _=>0))
    (affine (gateUp p true) (fun _=>0)) (affine (downMatrix p) (fun _=>0))

def blockOf {d w : ℕ} (ε : ℝ) (he : 0 < ε) (p : BlockSlot d w → ℝ) :
    Block (d+1) where
  count := 1
  heads := fun _=>headOf p
  attNorm := rms (normGain p false) ε he
  attBias := fun _=>0
  afterAtt := identity
  ffNorm := rms (normGain p true) ε he
  ff := ffOf p
  afterFF := identity

def layerWeights {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (θ : Theta A O d L w) (l : Fin L) : BlockSlot d (w l) → ℝ :=
  fun p => θ (.inr (.inr (.inr ⟨l,p⟩)))

def embeddingOf {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (θ : Theta A O d L w) (a : A) : V (d+1) :=
  fun j => θ (.inl (a,j))
def outputMatrix {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (θ : Theta A O d L w) : O → Fin (d+1) → ℝ :=
  fun b j => θ (.inr (.inl (b,j)))
def finalGain {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (θ : Theta A O d L w) : V (d+1) :=
  fun j => θ (.inr (.inr (.inl j)))

def readoutOf {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (ε : ℝ) (he : 0 < ε) (θ : Theta A O d L w) :
    LocalMap (Fin (d+1)) O :=
  compose (affine (outputMatrix θ) (fun _=>0)) (rms (finalGain θ) ε he)

def modelOf {A O : Type*} [Fintype A] [Fintype O]
    {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε)
    (θ : Theta A O d L w) : Model A O (d+1) where
  depth := L
  blocks := fun l=>blockOf ε he (layerWeights θ l)
  embed := embeddingOf θ
  pos := fun _ _=>0
  posBound := 0
  posBound_nonneg := le_rfl
  pos_bounded := by intros; intro j; simp
  readout := readoutOf ε he θ

-- The witness is an ordinary point of the full parameter space,
-- not a constrained curve or a singleton parameter type.
def blockWitness {d : ℕ} (F : AnchorSimulation.MeanSpec d) (G : FFSpec d)
    (ε s t : ℝ) : BlockSlot d G.width → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (a,j))) =>
      Fin.cases (baseDen d ε*F.bias a) (fun k=>baseDen d ε/s*F.W a k) j
  | .inr (.inr (.inr (.inl (j,a)))) =>
      Fin.cases (fun _ : Fin d=>0) (fun k a'=>if a'=k then s else 0) j a
  | .inr (.inr (.inr (.inr (.inl (b,a,j))))) =>
      if b then Fin.cases (baseDen d ε*1) (fun k=>baseDen d ε/s*0) j
      else Fin.cases (baseDen d ε*(t*G.bias a)) (fun k=>baseDen d ε/s*(t*G.W a k)) j
  | .inr (.inr (.inr (.inr (.inr (j,a))))) =>
      Fin.cases (fun _ : Fin G.width=>0) (fun k a'=>s/t*G.out k a') j a

theorem blockWitness_exact {d : ℕ} (F : AnchorSimulation.MeanSpec d) (G : FFSpec d)
    (ε s t : ℝ) (he : 0 < ε) :
    blockOf ε he (blockWitness F G ε s t) = referenceBlock F G ε s t he := by
  rfl

def meanOf {d : ℕ} : Primitive d → AnchorSimulation.MeanSpec d
  | .mean F => ⟨F.W,F.bias⟩
  | .hinges _ => zeroMean d

theorem compiled_block_slots {d : ℕ} (op : Primitive d)
    (ε s t : ℝ) (he : 0 < ε) :
    blockOf ε he (blockWitness (meanOf op) (concreteFFSpec op) ε s t) =
      compileOp (Transport.toOp op) ε s t he := by
  rw [blockWitness_exact]
  cases op <;> rfl

def widths {d : ℕ} (P : A11.Program d) : Fin P.depth → ℕ :=
  fun l => (concreteFFSpec (P.op l)).width

theorem widths_eq {d : ℕ} (P : A11.Program d) :
    widths P = fun l => primitiveFFWidth (P.op l) := by
  funext l
  exact concreteFF_width (P.op l)

def witnessTheta {A O : Type*} {d : ℕ} (P : A11.Program d)
    (emb : A → V d) (r : O → Fin d) (ε s t : ℝ) :
    Theta A O d P.depth (widths P)
  | .inl (a,j) => pack s (emb a) j
  | .inr (.inl (b,j)) =>
      baseDen d ε * Fin.cases 0 (fun k=>if k=r b then 1/s else 0) j
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr ⟨l,p⟩)) =>
      blockWitness (meanOf (P.op l)) (concreteFFSpec (P.op l)) ε s t p

theorem witness_blocks {A O : Type*} [Fintype A] [Fintype O]
    {d : ℕ} (P : A11.Program d) (emb : A → V d) (r : O → Fin d)
    (ε s t : ℝ) (he : 0 < ε) (l : Fin P.depth) :
    (modelOf ε he (witnessTheta P emb r ε s t)).blocks l =
      compileOp (Transport.toOp (P.op l)) ε s t he :=
  compiled_block_slots (P.op l) ε s t he

theorem witness_readout {A O : Type*} {d : ℕ} (P : A11.Program d)
    (emb : A → V d) (r : O → Fin d) (ε s t : ℝ) (he : 0 < ε)
    (x : V (d+1)) (b : O) :
    evalMap (readoutOf ε he (witnessTheta P emb r ε s t)) x b =
      baseDen d ε * evalMap (finalReadout r ε s he) x b := by
  change evalMap (affine (fun a j=>baseDen d ε *
      Fin.cases 0 (fun k=>if k=r a then 1/s else 0) j) (fun _=>0))
      (evalMap (rms (fun _=>1) ε he) x) b = _
  unfold finalReadout
  change _ = baseDen d ε * evalMap
    (affine (fun a=>Fin.cases 0 (fun k=>if k=r a then 1/s else 0)) (fun _=>0))
    (evalMap (rms (fun _=>1) ε he) x) b
  rw [affine_eval,affine_eval,zero_add,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem witness_states {A O : Type*} [Fintype A] [Fintype O]
    {d : ℕ} (P : A11.Program d) (emb : A → V d) (r : O → Fin d)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) (a : ℕ → A) (l : ℕ) :
    states (modelOf ε he (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m))) a l =
      states (Modern.modernModel P emb r ε he m) a l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    let M := modelOf ε he (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m))
    let N := Modern.modernModel P emb r ε he m
    change states M a (l+1) = states N a (l+1)
    change states M a l = states N a l at ih
    by_cases hl : l < P.depth
    · have hm : l < M.depth := hl
      have hn : l < N.depth := hl
      rw [states,dif_pos hm,states,dif_pos hn,ih]
      exact congrArg (fun B => blockEval B (states N a l))
        (compiled_block_slots (P.op ⟨l,hl⟩) ε
          (BOSCode.q m) (Hardy.N m) he)
    · have hm : ¬l < M.depth := hl
      have hn : ¬l < N.depth := hl
      rw [states,dif_neg hm,states,dif_neg hn]
      exact ih

theorem witness_logits {A O : Type*} [Fintype A] [Fintype O]
    {d : ℕ} (P : A11.Program d) (emb : A → V d) (r : O → Fin d)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) (a : ℕ → A) (i : ℕ) :
    DenseDecoder.logits (modelOf ε he (witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m))) a i =
      DenseDecoder.logits (Modern.modernModel P emb r ε he m) a i := by
  funext b
  unfold DenseDecoder.logits
  rw [witness_states]
  exact witness_readout P emb r ε (BOSCode.q m) (Hardy.N m) he _ b


-- Close the existential class witness used by the abstract
-- theorems, not only a separately chosen concrete model.
/- Paper: Theorem 97 "Realization bridge" (Section 1.6). -/
theorem member_parameter_witness {A O : Type*} [Fintype A] [Fintype O]
    {d : ℕ} {P : A11.Program d} (ε : ℝ) (he : 0<ε)
    (M : Stack P A O) (hM : Modern.modernMember ε he M) :
    ∃ θ : Theta A O d P.depth (widths P),
      ∀ a : ℕ→A, ∀ i : ℕ,
        A11.logits M a i = DenseDecoder.logits (modelOf ε he θ) a i := by
  obtain ⟨emb,r,m,rfl⟩ := hM
  refine ⟨witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m),?_⟩
  intro a i
  exact (Modern.logits_model P emb r ε he m a i).trans
    (witness_logits P emb r ε he m a i).symm

-- All caps are restrictions of the same model family; no change of theta.
def finiteStep {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (ε : ℝ) (he : 0 < ε) (l n : ℕ)
    (z : (Fin n → V (d+1)) × Theta A O d L w) : Fin n → V (d+1) :=
  if h:l<L then
    fun i=>blockEval (blockOf ε he (layerWeights z.2 ⟨l,h⟩))
      (A01.extendStream z.1 (fun _=>0)) i.val
  else z.1

def profile (A : Type*) [Fintype A] (d L cap : ℕ)
    (w : Fin L → ℕ) (ε : ℝ) : A01.Profile (ℝ × (Fin L → ℕ)) where
  vocabSize := Fintype.card A
  cap := cap
  depth := L
  headCount := fun l=>if l<L then 1 else 0
  channelCount := fun l=>if h:l<L then w ⟨l,h⟩ else 0
  width := fun _ _=>d+1
  mask := fun _ _ i j=>j ≤ i
  scheme := (ε,w)

def family (A O : Type*) [Fintype A] (d L cap : ℕ)
    (w : Fin L → ℕ) (ε : ℝ) (he : 0 < ε) :
    A01.ParamFamily (ℝ × (Fin L → ℕ)) (fun _ _=>V (d+1)) (Theta A O d L w) where
  profile := profile A d L cap w ε
  steps := finiteStep ε he
  domains := fun _ _=>Set.univ

theorem finiteStep_consistent {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (ε : ℝ) (he : 0 < ε) (l cap : ℕ) :
    A01.PrefixConsistentOn (E := fun _=>V (d+1)) (F := fun _=>V (d+1))
      (Θ := Theta A O d L w) cap (fun _=>Set.univ) (finiteStep ε he l) := by
  intro m n hm h hn z hz
  refine ⟨Set.mem_univ _,?_⟩
  by_cases hl:l<L
  · funext i
    simp only [finiteStep,dif_pos hl,A01.restrictPrefix]
    apply block_prefix
    intro j hj
    have hjm : j < m := by have := i.isLt; rw [Fin.coe_castLE] at hj; omega
    have hjn : j<n := hjm.trans_le h
    simp [A01.extendStream,A01.restrictPrefix,hjm,hjn]
  · simp [finiteStep,hl]

theorem finiteStep_causal {A O : Type*} {d L : ℕ} {w : Fin L → ℕ}
    (ε : ℝ) (he : 0 < ε) (l n : ℕ) :
    A01.PrefixCausalOn (E := fun _ : Fin n=>V (d+1)) (F := fun _=>V (d+1))
      (Θ := Theta A O d L w) Set.univ (finiteStep ε he l n) :=
  A01.consistent_implies_causal n _ _ (finiteStep_consistent ε he l n) n le_rfl

theorem family_admissible {A O : Type*} [Fintype A] {d L cap : ℕ}
    {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε) (n : ℕ)
    (x : Fin n→V (d+1)) (θ : Theta A O d L w) (hn : 0<n) (hc : n≤cap) :
    (family A O d L cap w ε he).admissible n x θ := by
  refine ⟨hn,hc,?_⟩
  apply (A01.admissibleComp _ _ _ _).2
  intro l hl
  exact Set.mem_univ _

theorem family_run_matches {A O : Type*} [Fintype A] [Fintype O]
    {d L cap : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε)
    (θ : Theta A O d L w) (n : ℕ) (a : ℕ→A) (l : ℕ) :
    (A01.runOn (fun k=>(family A O d L cap w ε he).steps k n) l
      ((fun i=>input (modelOf ε he θ) a i.val),θ)).1 =
      fun i=>states (modelOf ε he θ) a l i.val := by
  induction l with
  | zero => rfl
  | succ l ih =>
    by_cases hl:l<L
    · simp only [family,modelOf] at ih
      funext i
      simp only [A01.runOn,A01.jointStep,family,finiteStep,dif_pos hl,
        A01.runOn_param,ih,states,modelOf]
      apply block_prefix
      intro j hj
      have hjn : j<n := by have := i.isLt; omega
      simp [A01.extendStream,hjn]
    · simpa [A01.runOn,A01.jointStep,family,finiteStep,states,modelOf,hl] using ih

theorem fixedInstance_matches {A O : Type*} [Fintype A] [Fintype O]
    {d L cap : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε)
    (θ : Theta A O d L w) (n : ℕ) (a : ℕ→A) :
    (A01.FixedInstance.mk (P:=family A O d L cap w ε he) θ).eval n
      (fun i=>input (modelOf ε he θ) a i.val) =
      fun i=>states (modelOf ε he θ) a L i.val :=
  family_run_matches (cap:=cap) ε he θ n a L

-- The zero additive positional channel and local V/O maps preserve the
-- existing homogeneous-input invariant, for every parameter point.
theorem homogeneous {A O : Type*} [Fintype A] [Fintype O]
    {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε)
    (θ : Theta A O d L w) (a : A) (i : ℕ) (b : O) :
    DenseDecoder.logits (modelOf ε he θ) (fun _=>a) i b =
      DenseDecoder.logits (modelOf ε he θ) (fun _=>a) 0 b := by
  exact model_homogeneous (modelOf ε he θ) (fun _=>rfl) a i b

theorem uniform_states {A O : Type*} [Fintype A] [Fintype O]
    {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε)
    (θ : Theta A O d L w) (a : ℕ→A) (l i : ℕ) :
    LocalMaps.Cube (radius (modelOf ε he θ) l)
      (states (modelOf ε he θ) a l i) :=
  states_bound (modelOf ε he θ) a l i

end
end LTIntRelease.LTabs.A11.ParameterProfile
