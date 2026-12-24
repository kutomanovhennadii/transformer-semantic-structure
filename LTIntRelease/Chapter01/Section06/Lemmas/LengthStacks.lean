/- Lemmas for Section 1.6, Definitions 94 and 95: the instances `LengthStack` of the class of the
component conditions, whose blocks depend on the length of the text. The finite sequences of working
states and the reference operations on them (the Lipschitz estimate of an operation C1 or C2); the
passage `LengthStack.ofStack` from the stacks of the library (`A11.Stack`, blocks on streams with the
prefix property): its run on a text of length `n` is the restriction of the physical run, its scores
are the logits of the library, the local contract and the readout contracts pass over; the passage
`LengthStack.ofDivision` from an instance of Definition 1 with a division of its profile
(Definition 3): its run is the run of the steps of the division on the transported states; the
accumulation of the local errors of the blocks on a text of one fixed length (the finite form of
`A11.physicalRun_close`). Helpers for Theorems 96 and 97. -/
import LTIntRelease.Chapter01.Section01.Lemmas
import LTIntRelease.Chapter01.Section06.Definitions
import LTIntRelease.Chapter01.Section06.Lemmas.Bridge
import LTIntRelease.Support.LTabs.A11.ReferenceProgram

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs

/-! ### Finite sequences of working states -/

theorem extendSequence_of_lt {n D : ℕ} (u : WorkingSequence n D) {t : ℕ} (ht : t < n) :
    extendSequence u t = u ⟨t, ht⟩ := by
  simp [extendSequence, ht]

/-- Every coordinate of a sequence of working states is bounded by its working norm. -/
theorem abs_le_workingNorm {n D : ℕ} (u : WorkingSequence n D) (i : Fin n) (j : Fin D) :
    |u i j| ≤ workingNorm u := by
  have h1 := norm_le_pi_norm u i
  have h2 := norm_le_pi_norm (u i) j
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h1

/-- A bound on every coordinate bounds the working norm. -/
theorem workingNorm_le {n D : ℕ} (u : WorkingSequence n D) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, |u i j| ≤ C) : workingNorm u ≤ C := by
  unfold workingNorm
  rw [pi_norm_le_iff_of_nonneg hC]
  intro i
  rw [pi_norm_le_iff_of_nonneg hC]
  intro j
  simpa [Real.norm_eq_abs] using h i j

/-- The continuation by zero of a bounded sequence of working states is in the cube. -/
theorem cube_extendSequence {n D : ℕ} (u : WorkingSequence n D) (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i j, |u i j| ≤ R) : A11.Cube R (extendSequence u) := by
  intro i j
  by_cases h : i < n
  · rw [extendSequence_of_lt u h]
    exact hu _ _
  · simp [extendSequence, h, hR]

/-- The reference operation of a primitive on finite sequences is Lipschitz with the constant
`A11.stepLip` for the working norm (the finite form of `A11.step_close`). -/
theorem primitiveOperation_close {D : ℕ} (op : A11.Primitive D) (n : ℕ)
    (u v : WorkingSequence n D) (e : ℝ) (he : 0 ≤ e)
    (h : workingNorm (fun i => u i - v i) ≤ e) :
    workingNorm (fun i => primitiveOperation op n u i - primitiveOperation op n v i) ≤
      A11.stepLip op * e := by
  have hclose : A11.Close (extendSequence u) (extendSequence v) e := by
    intro i j
    by_cases hi : i < n
    · rw [extendSequence_of_lt u hi, extendSequence_of_lt v hi]
      exact (abs_le_workingNorm (fun i => u i - v i) ⟨i, hi⟩ j).trans h
    · simp [extendSequence, hi, he]
  have hs := A11.step_close op _ _ e he hclose
  apply workingNorm_le _ (mul_nonneg (A11.stepLip_nonneg op) he)
  intro i j
  rw [← step_realized op n u i, ← step_realized op n v i]
  exact hs i j

/-- The library run of a program on the continuation by zero of a finite sequence, restricted to the
positions of the sequence, advances by the reference operation of the primitive. -/
theorem run_succ_restrict {d : ℕ} (P : A11.Program d) (n : ℕ) (u : WorkingSequence n d) (l : ℕ)
    (hl : l < P.depth) (i : Fin n) :
    A11.run P (extendSequence u) (l + 1) i =
      primitiveOperation (P.op ⟨l, hl⟩) n (fun j : Fin n => A11.run P (extendSequence u) l j) i := by
  rw [A11.run, dif_pos hl, ← step_realized]
  refine A11.step_prefix _ _ _ (i : ℕ) ?_
  intro t ht
  have htn : t < n := lt_of_le_of_lt ht i.2
  rw [extendSequence_of_lt _ htn]

/-! ### The accumulation of the error at one fixed length -/

/-- The finite form of `A11.physicalRun_close`. If the instance `M` has exact initialization and the
local accuracy `δ` at the length `n ≤ cap` on the cube `R`, and the reference run of the program on
the text `a` stays in the cube `R₀` with `R₀ + δ · errorFactor ≤ R`, then after `l ≤ P.depth` blocks the
states of the text are the representation of a sequence `v` that differs from the reference run (the
library run of `P` on the continuation by zero of the working states of the text) by at most
`δ · errorFactor P l` in the working norm. -/
theorem LengthStack.run_close {d : ℕ} {P : A11.Program d} {A O : Type*} (M : LengthStack P A O)
    (emb : A → WorkingState d) (cap : ℕ) (R₀ R δ : ℝ) (hR₀ : 0 ≤ R₀) (hδ : 0 ≤ δ)
    (hM : LengthLocalContract cap M emb R δ) (n : ℕ) (hn : n ≤ cap) (a : Fin n → A)
    (hi : ∀ l ≤ P.depth, A11.Cube R₀ (A11.run P (extendSequence (fun j => emb (a j))) l))
    (hsafe : ∀ l ≤ P.depth, R₀ + δ * A11.errorFactor P l ≤ R) (l : ℕ) (hl : l ≤ P.depth) :
    ∃ v : WorkingSequence n d, M.run n a l = (fun i => M.encode (v i)) ∧
      workingNorm (fun i : Fin n => v i - A11.run P (extendSequence (fun j => emb (a j))) l i) ≤
        δ * A11.errorFactor P l := by
  induction l with
  | zero =>
    refine ⟨fun i => emb (a i), ?_, ?_⟩
    · funext i
      exact hM.1 (a i)
    · have h0 : (fun i : Fin n => emb (a i) -
          A11.run P (extendSequence (fun j => emb (a j))) 0 i) = 0 := by
        funext i
        simp [A11.run, extendSequence_apply]
      rw [h0]
      simp [workingNorm, A11.errorFactor]
  | succ l ih =>
    have hlt : l < P.depth := hl
    obtain ⟨v, hv1, hv2⟩ := ih hlt.le
    have hR : 0 ≤ R :=
      le_trans (add_nonneg hR₀ (mul_nonneg hδ (A11.errorFactor_nonneg P l))) (hsafe l hlt.le)
    have hvR : workingNorm v ≤ R := by
      apply workingNorm_le v hR
      intro i j
      have h1 := (abs_le_workingNorm
        (fun i : Fin n => v i - A11.run P (extendSequence (fun j => emb (a j))) l i) i j).trans hv2
      have h2 := hi l hlt.le i j
      have h3 := hsafe l hlt.le
      have h4 := abs_add_le (v i j - A11.run P (extendSequence (fun j => emb (a j))) l i j)
        (A11.run P (extendSequence (fun j => emb (a j))) l i j)
      simp only [sub_add_cancel] at h4
      have h1' : |v i j - A11.run P (extendSequence (fun j => emb (a j))) l i j| ≤
          δ * A11.errorFactor P l := h1
      linarith
    obtain ⟨w, hw1, hw2⟩ := hM.2 n hn ⟨l, hlt⟩ v hvR
    have e1 : M.run n a (l + 1) = M.block n ⟨l, hlt⟩ (M.run n a l) := by
      rw [LengthStack.run, LengthStack.runFrom, dif_pos hlt]
      rfl
    refine ⟨w, ?_, ?_⟩
    · rw [e1, hv1]
      exact hw1
    · have e2 : (fun i : Fin n => w i -
          A11.run P (extendSequence (fun j => emb (a j))) (l + 1) i) =
          fun i => w i - primitiveOperation (P.op ⟨l, hlt⟩) n
            (fun j : Fin n => A11.run P (extendSequence (fun j => emb (a j))) l j) i := by
        funext i
        rw [run_succ_restrict P n _ l hlt i]
      rw [e2]
      have hnn : 0 ≤ δ * A11.errorFactor P l := mul_nonneg hδ (A11.errorFactor_nonneg P l)
      have hc := primitiveOperation_close (P.op ⟨l, hlt⟩) n v
        (fun j : Fin n => A11.run P (extendSequence (fun j => emb (a j))) l j)
        (δ * A11.errorFactor P l) hnn hv2
      have htri := norm_sub_le_norm_sub_add_norm_sub w
        (fun i => primitiveOperation (P.op ⟨l, hlt⟩) n v i)
        (fun i => primitiveOperation (P.op ⟨l, hlt⟩) n
          (fun j : Fin n => A11.run P (extendSequence (fun j => emb (a j))) l j) i)
      have hfact : δ * A11.errorFactor P (l + 1) =
          δ + A11.stepLip (P.op ⟨l, hlt⟩) * (δ * A11.errorFactor P l) := by
        rw [A11.errorFactor, dif_pos hlt]
        ring
      rw [hfact]
      exact htri.trans (add_le_add hw2 hc)

/-! ### The passage from the stacks of the library -/

/-- The instance of the class of the component conditions that a stack of the library
(`A11.Stack`, blocks on streams with the prefix property) defines: the block on a text of length `n`
extends the sequence of states to a stream by zero after the position `n - 1`, applies the block of
the stack and restricts the result to the first `n` positions; by the prefix property of the block
the continuation does not matter. -/
def LengthStack.ofStack {d : ℕ} {P : A11.Program d} {A O : Type*} (M : A11.Stack P A O) :
    LengthStack P A O where
  physicalWidth := M.physicalWidth
  encode := M.encode
  decode := M.decode
  leftInverse := M.leftInverse
  embed := M.embed
  block := fun _ l u i => M.block l (extendSequence u) i
  readout := M.readout

/-- The class of the instances `LengthStack.ofStack M` of the stacks `M` of a class `belongs` of the
library. -/
def LengthStack.ofStackClass {A O : Type*}
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, A11.Stack P A O → Prop) {d : ℕ}
    {P : A11.Program d} (N : LengthStack P A O) : Prop :=
  ∃ M : A11.Stack P A O, belongs M ∧ N = LengthStack.ofStack M

/-- The local contract of a stack of the library (`A11.LocalContract`, with the accuracy `δ ≥ 0`)
implies the length-wise local contract of `LengthStack.ofStack M` for every context length. -/
theorem LengthStack.ofStack_localContract {d : ℕ} {P : A11.Program d} {A O : Type*}
    (M : A11.Stack P A O) (emb : A → WorkingState d) (R δ : ℝ) (hδ : 0 ≤ δ)
    (h : A11.LocalContract M emb R δ) (cap : ℕ) :
    LengthLocalContract cap (LengthStack.ofStack M) emb R δ := by
  refine ⟨h.1, ?_⟩
  intro n _ l u hu
  have hR : 0 ≤ R := le_trans (norm_nonneg u) hu
  have hcube : A11.Cube R (extendSequence u) :=
    cube_extendSequence u R hR (fun i j => (abs_le_workingNorm u i j).trans hu)
  obtain ⟨v, hv1, hv2⟩ := h.2 l (extendSequence u) hcube
  refine ⟨fun i => v i, ?_, ?_⟩
  · funext i
    show M.block l (extendSequence (fun j => M.encode (u j))) i = M.encode (v i)
    have hpre := M.block_prefix l (extendSequence (fun j => M.encode (u j)))
      (A11.mapStream M.encode (extendSequence u)) (i : ℕ) (by
        intro j hj
        have hjn : j < n := lt_of_le_of_lt hj i.2
        simp only [A11.mapStream, extendSequence_of_lt _ hjn])
    exact hpre.trans (congrFun hv1 (i : ℕ))
  · apply workingNorm_le _ hδ
    intro i j
    show |v i j - primitiveOperation (P.op l) n u i j| ≤ δ
    rw [← step_realized (P.op l) n u i]
    exact hv2 i j

/-- The numeric class contract of the library for a class `belongs` of stacks gives the strong
component conditions (Definition 95) for the class of the instances `LengthStack.ofStack M`, at every
context length `cap`. -/
theorem strongComponentConditions_ofStack {A O : Type*} [DecidableEq A] (cap : ℕ)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, A11.Stack P A O → Prop)
    (h : A11.NumericClassContract A O belongs) :
    StrongComponentConditions A O cap (LengthStack.ofStackClass belongs) := by
  intro d P _ emb r R δ e _ _ hR hδ he
  obtain ⟨M, hM, hL, hN⟩ := h d P emb r R δ e hR hδ he
  exact ⟨LengthStack.ofStack M, ⟨M, hM, rfl⟩,
    LengthStack.ofStack_localContract M emb R δ hδ.le hL cap, hN⟩

/-- The class contract of the library for a class `belongs` of stacks gives the weak component
conditions (Definition 95) for the class of the instances `LengthStack.ofStack M`, at every context
length `cap`. -/
theorem weakComponentConditions_ofStack {A O : Type*} [DecidableEq A] (cap : ℕ)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, A11.Stack P A O → Prop)
    (h : A11.ClassContract A O belongs) :
    WeakComponentConditions A O cap (LengthStack.ofStackClass belongs) := by
  intro d P _ emb r R δ _ _ hR hδ
  obtain ⟨M, lam, e, hM, hlam, he, helam, hL, hS⟩ := h d P emb r R δ hR hδ
  exact ⟨LengthStack.ofStack M, lam, e, ⟨M, hM, rfl⟩, hlam, he, helam,
    LengthStack.ofStack_localContract M emb R δ hδ.le hL cap, hS⟩

/-- The text `bosText p` (the start symbol followed by `p`) is the beginning of the stream
`bosStream (streamOf p)` of the library. -/
theorem bosStream_streamOf {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : List A)
    (j : Fin (p.length + 1)) :
    LTIntRelease.Literature.ModernCausal.bosStream
        (LTIntRelease.Literature.ModernCausal.FiniteIdeal.streamOf p) j = bosText p j := by
  refine Fin.cases ?_ (fun m => ?_) j
  · simp [LTIntRelease.Literature.ModernCausal.bosStream, bosText]
  · simp [LTIntRelease.Literature.ModernCausal.bosStream, bosText,
      LTIntRelease.Literature.ModernCausal.FiniteIdeal.streamOf_get p m m.2]

/-! ### The passage from an instance of Definition 1 with a division of its profile -/

/-- Definition 94, the physical computation of an instance of Definition 1. For an instance `I` of an
architecture profile `σ`, external data `e`, a division `D` of the profile into `D.numSteps = P.depth`
steps (Definition 3), a representation `ρ` of the working states of the program `P` in the states of
the width `w`, identifications `iso ℓ` of the live spaces `D.LiveSpace ℓ` of all boundaries
`ℓ ≤ D.numSteps` with the one space `Fin w → ℝ` of the states of a position, the embedding `emb` of
the tokens and the readout `rd` of one state: the stack whose block `l` on a text of length `n` is the
step `D.step n l` of the division at the admissible parameters `z = (I.theta, e)`, transported by the
identifications from the states of the boundary `l` to the states of the boundary `l + 1`. By
`LengthStack.ofDivision_runFrom` the run of this stack is the run `A01.runOn` of the steps of the
division on the transported states, so the physical computation is the computation of the instance
on its own states. The readout `rd` is an argument of the passage; `LengthStack.ofDivision_scores`
shows that the scores are the output of the instance when `rd` reads the readout of the division. The
step `D.step n l` is a total function, and outside its domain `D.stepDomain n l` its value is the
conditional value of the operators, so the class of the instances of Definition 1 that is meant here
requires that the states `encode ∘ u` with `workingNorm u ≤ R` lie in the domain `D.stepDomain n l`
(for the profile `modernProfile` the domain is the whole space, `mem_stepDomain`). -/
def LengthStack.ofDivision {σ : ArchitectureProfile} (D : Division σ) (I : ArchitectureInstance σ)
    (e : σ.Ext) {d : ℕ} (P : A11.Program d) (hD : D.numSteps = P.depth) {A O : Type*} (w : ℕ)
    (ρ : Representation d (WorkingState w))
    (iso : ∀ ℓ, ℓ ≤ D.numSteps → D.LiveSpace ℓ ≃ WorkingState w) (emb : A → WorkingState w)
    (rd : WorkingState w → O → ℝ) : LengthStack P A O where
  physicalWidth := w
  encode := ρ.encode
  decode := ρ.decode
  leftInverse := ρ.left_inverse
  embed := emb
  block := fun n l u i =>
    iso (l + 1) (by have := l.2; omega)
      (D.step n l (fun j => (iso l (by have := l.2; omega)).symm (u j), (I.theta, e)) i)
  readout := rd

/-- The run of `LengthStack.ofDivision` from transported states is the transported run `A01.runOn` of
the steps `D.step n` of the division at the parameters `(I.theta, e)`: after `l ≤ D.numSteps` blocks
the state of the position `i` is the image under `iso l` of the state `i` at the boundary `l`. -/
theorem LengthStack.ofDivision_runFrom {σ : ArchitectureProfile} (D : Division σ)
    (I : ArchitectureInstance σ) (e : σ.Ext) {d : ℕ} (P : A11.Program d)
    (hD : D.numSteps = P.depth) {A O : Type*} (w : ℕ) (ρ : Representation d (WorkingState w))
    (iso : ∀ ℓ, ℓ ≤ D.numSteps → D.LiveSpace ℓ ≃ WorkingState w) (emb : A → WorkingState w)
    (rd : WorkingState w → O → ℝ) (n : ℕ) (x₀ : D.StateSpace 0 n) (l : ℕ) (hl : l ≤ D.numSteps) :
    (LengthStack.ofDivision D I e P hD w ρ iso emb rd (O := O)).runFrom n
        (fun i => iso 0 (Nat.zero_le _) (x₀ i)) l =
      fun i => iso l hl ((A01.runOn (D.step n) l (x₀, (I.theta, e))).1 i) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hlt : l < P.depth := by omega
    have ih' := ih (by omega)
    have hp : A01.runOn (D.step n) l (x₀, (I.theta, e)) =
        ((A01.runOn (D.step n) l (x₀, (I.theta, e))).1, (I.theta, e)) :=
      Prod.ext rfl (A01.runOn_param _ _ _)
    have key := congrArg (D.step n l) hp
    funext i
    rw [LengthStack.runFrom, dif_pos hlt, ih']
    show iso (l + 1) _ (D.step n l (fun j =>
        (iso l _).symm (iso l _ ((A01.runOn (D.step n) l (x₀, (I.theta, e))).1 j)),
        (I.theta, e)) i) = iso (l + 1) hl
      (D.step n l (A01.runOn (D.step n) l (x₀, (I.theta, e))) i)
    simp only [Equiv.symm_apply_apply]
    rw [key]

/-- If the embedding of the tokens is the transported input map of the division, so that the initial
states of every text `a` are the images of `D.inputState a (I.theta, e)`, then the physical run of
`LengthStack.ofDivision` on `a` after `l ≤ D.numSteps` blocks is the transported computation of the
division on the input state of `a`: the physical computation is the computation of the instance on its
own states. -/
theorem LengthStack.ofDivision_run {σ : ArchitectureProfile} (D : Division σ)
    (I : ArchitectureInstance σ) (e : σ.Ext) {d : ℕ} (P : A11.Program d)
    (hD : D.numSteps = P.depth) {O : Type*} (w : ℕ) (ρ : Representation d (WorkingState w))
    (iso : ∀ ℓ, ℓ ≤ D.numSteps → D.LiveSpace ℓ ≃ WorkingState w)
    (rd : WorkingState w → O → ℝ) (emb : σ.Token → WorkingState w)
    (hemb : ∀ (n : ℕ) (a : Fin n → σ.Token), (fun i => emb (a i)) =
      fun i => iso 0 (Nat.zero_le _) (D.inputState a (I.theta, e) i))
    (n : ℕ) (a : Fin n → σ.Token) (l : ℕ) (hl : l ≤ D.numSteps) :
    (LengthStack.ofDivision D I e P hD w ρ iso emb rd).run n a l =
      fun i => iso l hl
        ((A01.runOn (D.step n) l (D.inputState a (I.theta, e), (I.theta, e))).1 i) := by
  unfold LengthStack.run
  show (LengthStack.ofDivision D I e P hD w ρ iso emb rd).runFrom n (fun i => emb (a i)) l = _
  rw [hemb n a]
  exact LengthStack.ofDivision_runFrom D I e P hD w ρ iso emb rd n _ l hl

/-- The output scores of `LengthStack.ofDivision` at the position `i` of an admissible text `a` are the
output of the instance: if the readout `rd` reads the readout `D.readoutOf` of the division on every
state at the last boundary (the hypothesis `hrd`, where `out n` reads the scores of one position from
an output of length `n`), then `LengthStack.scores` of the text is `out n (σ.output a (I.theta, e)) i`,
the output of the instance of Definition 1. -/
theorem LengthStack.ofDivision_scores {σ : ArchitectureProfile} (D : Division σ)
    (I : ArchitectureInstance σ) (e : σ.Ext) {d : ℕ} (P : A11.Program d)
    (hD : D.numSteps = P.depth) {O : Type*} (w : ℕ) (ρ : Representation d (WorkingState w))
    (iso : ∀ ℓ, ℓ ≤ D.numSteps → D.LiveSpace ℓ ≃ WorkingState w)
    (rd : WorkingState w → O → ℝ) (emb : σ.Token → WorkingState w)
    (hemb : ∀ (n : ℕ) (a : Fin n → σ.Token), (fun i => emb (a i)) =
      fun i => iso 0 (Nat.zero_le _) (D.inputState a (I.theta, e) i))
    (out : (n : ℕ) → σ.Output n → Fin n → O → ℝ)
    (hrd : ∀ (n : ℕ) (x : D.StateSpace D.numSteps n) (i : Fin n),
      out n (D.readoutOf x (I.theta, e)) i = rd (iso D.numSteps le_rfl (x i)))
    (n : ℕ) (a : Fin n → σ.Token) (ha : σ.Admissible a (I.theta, e)) (i : Fin n) :
    (LengthStack.ofDivision D I e P hD w ρ iso emb rd).scores n a i =
      out n (σ.output a (I.theta, e)) i := by
  have hrun := LengthStack.ofDivision_run D I e P hD w ρ iso rd emb hemb n a D.numSteps le_rfl
  have hfin := (complete_live_boundaries D a (I.theta, e) ha).2.2
  have hr : (LengthStack.ofDivision D I e P hD w ρ iso emb rd).run n a P.depth =
      (LengthStack.ofDivision D I e P hD w ρ iso emb rd).run n a D.numSteps :=
    congrArg _ hD.symm
  have key := hrd n (A01.runOn (D.step n) D.numSteps (D.inputState a (I.theta, e), (I.theta, e))).1 i
  rw [hfin] at key
  unfold LengthStack.scores
  rw [hr, hrun]
  exact key.symm

end
end LTIntRelease.LTInt.Ch1
