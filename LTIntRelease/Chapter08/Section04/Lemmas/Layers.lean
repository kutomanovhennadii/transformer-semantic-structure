/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The layers of the exact
program of Theorem 758 and the resulting profile. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Registers

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11
noncomputable section
set_option linter.unusedSectionVars false

section Layers
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ)

instance exPre_finite : Finite (ExPre K M) :=
  (List.finite_length_le (ExTok K) (M + 3)).to_subtype

/-- The largest length of a declared history. -/
def exLm : ℕ := Finset.univ.sup (fun κ : K.Kind => (K.history κ).length)

theorem le_exLm (κ : K.Kind) : (K.history κ).length ≤ exLm K :=
  Finset.le_sup (f := fun κ : K.Kind => (K.history κ).length) (Finset.mem_univ κ)

/-- The number of layers. -/
def exDepth : ℕ := 5 + 2 * M + exLm K

/-! ### Attention layers -/

/-- The attention layer in which the register `r` receives the mean of the register `f r`. -/
def meanSpecOf (f : ExReg K M → Option (ExReg K M)) : MeanSpec (exWidth K M) where
  W := fun j => match f ((exEq K M).symm j) with
    | some s => Pi.single (exEq K M s) 1
    | none => 0
  bias := fun _ => 0

/-- The position register collects the mean of the BOS register. -/
def fPos : ExReg K M → Option (ExReg K M)
  | .pos => some .bos
  | _ => none

/-- The prefix registers collect the means of the marks. -/
def fPre : ExReg K M → Option (ExReg K M)
  | .pre j a => some (.mark j a)
  | _ => none

/-- The readings of the act `n` collect the means of the blocks. -/
def fRead (n : ℕ) : ExReg K M → Option (ExReg K M)
  | .role (.reading n' k c) => if (n' : ℕ) = n then some (.role (.value k c)) else none
  | _ => none

/-- The attention layers: the numbers `0`, `2` and the odd numbers `3, 5, …, 3 + 2M`. -/
def exAttn (m : ℕ) : Option (MeanSpec (exWidth K M)) :=
  if m = 0 then some (meanSpecOf K M (fPos K M))
  else if m = 2 then some (meanSpecOf K M (fPre K M))
  else if 3 ≤ m ∧ m % 2 = 1 ∧ m ≤ 3 + 2 * M then
    some (meanSpecOf K M (fRead K M ((m - 3) / 2)))
  else none

/-! ### The mark layer -/

/-- The mark layer adds `1` to `mark (i - 1) a` at the position `i` with the token `a`. -/
def markY (x : MarkDesc K M) : Work (exWidth K M) := ofReg K M (fun r => match r with
  | .mark j a => if x.2 = some a ∧ (j : ℕ) + 1 = (x.1 : ℕ) then 1 else 0
  | _ => 0)

/-- The mark layer. -/
def markSpec : HingeSpec (exWidth K M) :=
  codeLayer (markSel K M) (markCode K M) (markY K M) (fun x x' h => by rw [markCode_inj K M h])

theorem markSpec_spec :
    (∀ x (u : Work (exWidth K M)), (∀ j, u (markSel K M j) = markCode K M x j) → ∀ t,
      ∑ n, (markSpec K M).out t n * hinge (affineValue ((markSpec K M).W n)
        ((markSpec K M).bias n) u) = markY K M x t) ∧
    ∀ t, (∀ x, markY K M x t = 0) → ∀ n, (markSpec K M).out t n = 0 :=
  codeLayer_spec _ _ _ _

/-! ### The act layers -/

/-- The words of the string of term symbols. -/
def termOf : List (ExTok K) → Option (List (TSym S))
  | [] => some []
  | .inl (.inl x) :: r => (termOf r).map (x :: ·)
  | _ :: _ => none

/-- The number of the leading term symbols. -/
def termLen : List (ExTok K) → ℕ
  | .inl (.inl _) :: r => termLen r + 1
  | _ => 0

/-- The value that the act `n` forms at the position `n + 1`, from the raw prefix `w` and the
assignment `g` that is read. -/
def actVal (h : OperationTable S) (n : ℕ) (w : List (ExTok K)) (g : ExAsg K M) :
    Option (TypedValue C) :=
  match termOf K w with
  | some t => if t.length = n + 1 then
      (match t[n]? with
        | some x => some (applyTable h x ((operands S t n).filterMap
            (fun a => if ha : a < M then g ⟨a, ha⟩ else none)))
        | none => none)
    else none
  | none => none

/-- The table of the act `n`. -/
def actY (h : OperationTable S) (n : ℕ) (x : ActDesc K M) : Work (exWidth K M) :=
  ofReg K M (fun r => match r with
    | .role (.value k v) =>
        if (k : ℕ) = n then (match actVal K M h n x.1.1 x.2 with
          | some c => unitCode c v
          | none => 0) else 0
    | _ => 0)

/-- The layer of the act `n`. -/
def actSpec (h : OperationTable S) (n : Fin (M + 1)) : HingeSpec (exWidth K M) :=
  codeLayer (actSel K M n) (actCode K M) (actY K M h n) (fun x x' hx => by rw [actCode_inj K M hx])

theorem actSpec_spec (h : OperationTable S) (n : Fin (M + 1)) :
    (∀ x (u : Work (exWidth K M)), (∀ j, u (actSel K M n j) = actCode K M x j) → ∀ t,
      ∑ m, (actSpec K M h n).out t m * hinge (affineValue ((actSpec K M h n).W m)
        ((actSpec K M h n).bias m) u) = actY K M h n x t) ∧
    ∀ t, (∀ x, actY K M h n x t = 0) → ∀ m, (actSpec K M h n).out t m = 0 :=
  codeLayer_spec _ _ _ _

/-! ### The output layer -/

/-- The symbols of the language in a list of tokens. -/
def toL (w : List (ExTok K)) : List (LSym S) := w.filterMap Sum.getLeft?

/-- The conditional law of the next token after a prefix of a text, for the value `c`; zero if the
prefix is not a proper prefix of a text. -/
def condPre (lam : ℝ) (G : Background S) (w : List (LSym S)) (c : TypedValue C) (y : LSym S) :
    ℝ :=
  open Classical in
  if hw : ∃ ω : WitnessText S M, w.length < (witnessString ω).length ∧
      w = (witnessString ω).take w.length then
    conditionalLaw lam G hw.choose c w.length y
  else 0

/-- The value of the term read from the block of its last subterm. -/
def outC (w : List (ExTok K)) (g : ExAsg K M) : Option (TypedValue C) :=
  if h : 0 < termLen K w ∧ termLen K w - 1 < M then g ⟨termLen K w - 1, h.2⟩ else none

/-- The truncated logarithm of the conditional law that the output layer writes. -/
def outVal (lam : ℝ) (G : Background S) (B : ℝ) (w : List (ExTok K)) (g : ExAsg K M)
    (y : LSym S) : ℝ :=
  match outC K M w g with
  | some c => truncLog B (condPre M lam G (toL K w) c y)
  | none =>
    open Classical in
    if hne : Nonempty (TypedValue C) then truncLog B (condPre M lam G (toL K w) hne.some y)
    else 0

/-- The table of the output layer. -/
def outY (lam : ℝ) (G : Background S) (B : ℝ) (x : ActDesc K M) : Work (exWidth K M) :=
  ofReg K M (fun r => match r with
    | .out y => outVal K M lam G B x.1.1 x.2 y
    | _ => 0)

/-- The output layer. -/
def outSpec (lam : ℝ) (G : Background S) (B : ℝ) : HingeSpec (exWidth K M) :=
  codeLayer (actSel K M (Fin.last M)) (actCode K M) (outY K M lam G B)
    (fun x x' hx => by rw [actCode_inj K M hx])

theorem outSpec_spec (lam : ℝ) (G : Background S) (B : ℝ) :
    (∀ x (u : Work (exWidth K M)), (∀ j, u (actSel K M (Fin.last M) j) = actCode K M x j) →
      ∀ t, ∑ m, (outSpec K M lam G B).out t m * hinge (affineValue ((outSpec K M lam G B).W m)
        ((outSpec K M lam G B).bias m) u) = outY K M lam G B x t) ∧
    ∀ t, (∀ x, outY K M lam G B x t = 0) → ∀ m, (outSpec K M lam G B).out t m = 0 :=
  codeLayer_spec _ _ _ _

/-! ### The mass layers -/

/-- The neurons of the mass layer `i`: all joint states of all kinds at the step `i`. -/
abbrev MNeu (i : ℕ) : Type := Σ κ : K.Kind, K.State κ i

/-- The input of the neuron `x` of the kind `κ`: the register `mass κ i x`. -/
def massW (κ : K.Kind) (i : ℕ) (x : K.State κ i) : Work (exWidth K M) :=
  if hi : i < (K.history κ).length + 1 then Pi.single (exEq K M (.role (.mass κ ⟨i, hi⟩ x))) 1
  else 0

/-- The output coefficient of a neuron of the mass layer `i` at a register: the entry of the step
matrix, at the registers `mass κ (i + 1) t`. -/
def massOut (h : OperationTable S) (i : ℕ) : ExReg K M → MNeu K i → ℝ
  | .role (.mass κ' j t), n =>
      if hκ : n.1 = κ' then
        (if hj : (j : ℕ) = i + 1 then
          stepMatrix ((K.history κ').step h i) (hj ▸ t) (hκ ▸ n.2) else 0)
      else 0
  | _, _ => 0

/-- The mass layer `i`: `mass κ (i + 1) t += ∑ x, stepMatrix t x * relu (mass κ i x)`. -/
def massSpec (h : OperationTable S) (i : ℕ) : HingeSpec (exWidth K M) where
  width := Fintype.card (MNeu K i)
  W := fun n => massW K M (((Fintype.equivFin (MNeu K i)).symm n).1) i
    (((Fintype.equivFin (MNeu K i)).symm n).2)
  bias := fun _ => 0
  out := fun c n => massOut K M h i ((exEq K M).symm c) ((Fintype.equivFin (MNeu K i)).symm n)

/-! ### The program -/

/-- A local layer with common selectors and with output coefficients for each operation table. -/
structure ExLayer where
  width : ℕ
  W : Fin width → Work (exWidth K M)
  bias : Fin width → ℝ
  out : OperationTable S → Fin (exWidth K M) → Fin width → ℝ

/-- The layer for the table `h`. -/
def ExLayer.spec (L : ExLayer K M) (h : OperationTable S) : HingeSpec (exWidth K M) :=
  ⟨L.width, L.W, L.bias, L.out h⟩

/-- The table enters only the coefficients that write the values of the subterms and the masses. -/
def ExLayer.ResultOnly (L : ExLayer K M) : Prop :=
  ∀ h h' c, (∀ k v, exRole K M c ≠ some (.value k v)) →
    (∀ κ i x, exRole K M c ≠ some (.mass κ i x)) → L.out h c = L.out h' c

/-- A layer that does not depend on the table. -/
def ExLayer.fixed (F : HingeSpec (exWidth K M)) : ExLayer K M := ⟨F.width, F.W, F.bias, fun _ => F.out⟩

/-- The layer of the act `n` for all tables. -/
def ExLayer.act (n : Fin (M + 1)) : ExLayer K M where
  width := (codeBase (actSel K M n) (actCode K M)).width
  W := (codeBase (actSel K M n) (actCode K M)).W
  bias := (codeBase (actSel K M n) (actCode K M)).bias
  out := fun h => (actSpec K M h n).out

/-- The mass layer `i` for all tables. -/
def ExLayer.mass (i : ℕ) : ExLayer K M where
  width := Fintype.card (MNeu K i)
  W := fun n => massW K M (((Fintype.equivFin (MNeu K i)).symm n).1) i
    (((Fintype.equivFin (MNeu K i)).symm n).2)
  bias := fun _ => 0
  out := fun h => (massSpec K M h i).out

theorem actY_common (h : OperationTable S) (n : ℕ) (x : ActDesc K M) (r : ExReg K M)
    (hr : ∀ k v, r ≠ .role (.value k v)) : actY K M h n x (exEq K M r) = 0 := by
  unfold actY
  rw [ofReg_apply]
  cases r with
  | role ρ =>
    cases ρ with
    | value k v => exact absurd rfl (hr k v)
    | _ => rfl
  | _ => rfl

theorem massOut_common (h : OperationTable S) (i : ℕ) (r : ExReg K M)
    (hr : ∀ κ j x, r ≠ .role (.mass κ j x)) (n : MNeu K i) : massOut K M h i r n = 0 := by
  cases r with
  | role ρ =>
    cases ρ with
    | mass κ j x => exact absurd rfl (hr κ j x)
    | _ => rfl
  | _ => rfl

theorem ExLayer.act_resultOnly (n : Fin (M + 1)) : ExLayer.ResultOnly K M (ExLayer.act K M n) := by
  intro h h' c hv _
  obtain ⟨r, rfl⟩ := (exEq K M).surjective c
  have hr : ∀ k v, r ≠ .role (.value k v) := by
    rintro k v rfl
    exact hv k v (exRole_exEq K M _)
  funext m
  exact ((actSpec_spec K M h n).2 _ (fun x => actY_common K M h n x r hr) m).trans
    ((actSpec_spec K M h' n).2 _ (fun x => actY_common K M h' n x r hr) m).symm

theorem ExLayer.mass_resultOnly (i : ℕ) : ExLayer.ResultOnly K M (ExLayer.mass K M i) := by
  intro h h' c _ hm
  obtain ⟨r, rfl⟩ := (exEq K M).surjective c
  have hr : ∀ κ j x, r ≠ .role (.mass κ j x) := by
    rintro κ j x rfl
    exact hm κ j x (exRole_exEq K M _)
  funext m
  show massOut K M h i ((exEq K M).symm (exEq K M r)) _ =
    massOut K M h' i ((exEq K M).symm (exEq K M r)) _
  rw [Equiv.symm_apply_apply, massOut_common K M h i r hr, massOut_common K M h' i r hr]

/-- The local layers for all tables. -/
def exLayer (lam : ℝ) (G : Background S) (B : ℝ) (m : ℕ) : ExLayer K M :=
  if m = 1 then ExLayer.fixed K M (markSpec K M)
  else if hm : m < 3 + 2 * M ∧ m % 2 = 0 ∧ 4 ≤ m then ExLayer.act K M ⟨(m - 4) / 2, by omega⟩
  else if m < 4 + 2 * M + exLm K then ExLayer.mass K M (m - (4 + 2 * M))
  else ExLayer.fixed K M (outSpec K M lam G B)

theorem exLayer_resultOnly (lam : ℝ) (G : Background S) (B : ℝ) (m : ℕ) :
    ExLayer.ResultOnly K M (exLayer K M lam G B m) := by
  unfold exLayer
  split_ifs
  · exact fun _ _ _ _ _ => rfl
  · exact ExLayer.act_resultOnly K M _
  · exact ExLayer.mass_resultOnly K M _
  · exact fun _ _ _ _ _ => rfl

/-- The local layers for the table `h`. -/
def exLocal (lam : ℝ) (G : Background S) (B : ℝ) (h : OperationTable S) (m : ℕ) :
    HingeSpec (exWidth K M) := ExLayer.spec K M (exLayer K M lam G B m) h

theorem exLocal_eq (lam : ℝ) (G : Background S) (B : ℝ) (h : OperationTable S) (m : ℕ) :
    exLocal K M lam G B h m =
      if m = 1 then markSpec K M
      else if hm : m < 3 + 2 * M ∧ m % 2 = 0 ∧ 4 ≤ m then actSpec K M h ⟨(m - 4) / 2, by omega⟩
      else if m < 4 + 2 * M + exLm K then massSpec K M h (m - (4 + 2 * M))
      else outSpec K M lam G B := by
  unfold exLocal exLayer
  split_ifs <;> rfl

/-- The layer number `m` of the program. -/
def exOp (lam : ℝ) (G : Background S) (B : ℝ) (h : OperationTable S) (m : ℕ) :
    Primitive (exWidth K M) :=
  match exAttn K M m with
  | some F => .mean F
  | none => .hinges (exLocal K M lam G B h m)

/-- The mass layers have the layer number `4 + 2M + i` and give the masses of the step `i + 1`;
the registers `mass κ 0` hold the initial masses, which are replaced at the layer `0`. -/
def exMassLayer (κ : K.Kind) (j : Fin ((K.history κ).length + 1)) : ℕ :=
  if (j : ℕ) = 0 then 0 else 4 + 2 * M + j

/-- The exact profile of Theorem 758. -/
def exProfile (lam : ℝ) (G : Background S) (B : ℝ) : WitnessProfile K M where
  width := exWidth K M
  depth := exDepth K M
  attention := fun l => exAttn K M l.val
  localWidth := fun l => (exLayer K M lam G B l.val).width
  localW := fun l => (exLayer K M lam G B l.val).W
  localBias := fun l => (exLayer K M lam G B l.val).bias
  localOut := fun h l => (exLayer K M lam G B l.val).out h
  op := fun h l => exOp K M lam G B h l.val
  op_attention := by
    intro h l F hF
    have hF' : exAttn K M l.val = some F := hF
    simp only [exOp, hF']
  op_local := by
    intro h l hl
    have hl' : exAttn K M l.val = none := hl
    have e : exOp K M lam G B h l.val = .hinges (exLocal K M lam G B h l.val) := by
      simp only [exOp, hl']
    exact e
  embedding := exEmb K M
  output := fun y => exEq K M (.out y)
  coord := fun r => exEq K M (.role r)
  role := exRole K M
  role_eq_some := by
    intro c r
    unfold exRole
    constructor
    · intro hc
      split at hc
      · rename_i ρ hρ
        injection hc with hc
        subst hc
        rw [← hρ]
        simp
      · simp at hc
    · intro hc
      subst hc
      simp
  output_unmarked := fun y => exRole_exEq K M (.out y)
  localOut_common := fun h h' l c hv hm => exLayer_resultOnly K M lam G B l.val h h' c hv hm
  valueLayer := fun k => 5 + 2 * k
  readingLayer := fun n => 4 + 2 * n
  massLayer := exMassLayer K M
  valueLayer_le := by
    intro k
    have := k.isLt
    simp only [exDepth]
    omega
  massLayer_le := by
    intro κ j
    have h1 := j.isLt
    have h2 := le_exLm K κ
    simp only [exDepth, exMassLayer]
    split_ifs <;> omega
  value_before_reading := by
    intro k n hkn
    have : (k : ℕ) < n := hkn
    show 5 + 2 * (k : ℕ) < 4 + 2 * (n : ℕ)
    omega
  reading_before_value := by
    intro k
    simp only [Fin.coe_castSucc]
    omega
  reading_attention := by
    intro n
    have hn := n.isLt
    refine ⟨⟨3 + 2 * n, by simp only [exDepth]; omega⟩, meanSpecOf K M (fRead K M n), by show 4 + 2 * (n : ℕ) = 3 + 2 * (n : ℕ) + 1; omega, ?_, ?_⟩
    · show exAttn K M (3 + 2 * n) = _
      have h1 : (3 + 2 * (n : ℕ) - 3) / 2 = n := by omega
      simp only [exAttn]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), h1]
    · intro k c
      simp [meanSpecOf, fRead]

end Layers

end
end LTIntRelease.LTInt.Ch8
