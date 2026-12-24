/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Definitions used in
Theorem 758: operation tables, the postfix parse, natural and mixed histories, declared joint
histories, the law of the texts and the risk; then runs with replaced representations, the finite
profile with its marked representations, and the properties of items 1 and 3 of the theorem. -/
import LTIntRelease.Chapter08.Section01
import LTIntRelease.Chapter02.Revised.WitnessSig
import LTIntRelease.Support.LTabs.A11.ModernBridge
import Mathlib.Probability.StrongLaw

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R
noncomputable section

section Tables
variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)

/-! ### Operation tables and values of terms -/

/-- An operation table: the values of all constructors of the signature on all their rows; `none`
is the value "undefined". -/
abbrev OperationTable : Type := ∀ (q : Q) (f : S.Op q), (∀ i, C (S.arg f i)) → Option (C q)

/-- `h_*`: the table of the language. -/
def languageTable : OperationTable S := fun _ f a => S.run f a

variable {S} in
/-- The value of a term under the table `h`: names have their values and constructors act by the
strict totalization of the table. -/
def termValue (h : OperationTable S) : {q : Q} → {t : List (TSym S)} → TD S q t → Option (C q)
  | _, _, .name _ a => some a
  | _, _, .op _ f _ ds => strictApply (h _ f) (fun i => termValue h (ds i))

variable {S} in
open Classical in
/-- The value of a typed string under the table `h`. -/
def valueOf (h : OperationTable S) (p : Q × List (TSym S)) : Option (C p.1) :=
  if H : Nonempty (TD S p.1 p.2) then termValue h H.some else none

/-! ### The postfix parse -/

/-- One step of the postfix parse. The state is the number of the symbols read and the addresses
of the completed subterms that have not been used yet, the last one first. A symbol of arity `m`
takes the last `m` of them, and its own address is added. -/
def parseStep (st : ℕ × List ℕ) (x : TSym S) : ℕ × List ℕ :=
  (st.1 + 1, st.1 :: st.2.drop (tsAr S x))

/-- The addresses of the completed and unused subterms after a prefix. -/
def parseStack (w : List (TSym S)) : List ℕ := (w.foldl (parseStep S) (0, [])).2

/-- The completion addresses of the operands of the symbol number `k` of the string `w`, from the
first operand to the last one. They depend only on the raw prefix and not on a table. -/
def operands (w : List (TSym S)) (k : ℕ) : List ℕ :=
  match w[k]? with
  | none => []
  | some x => ((parseStack S (w.take k)).take (tsAr S x)).reverse

/-! ### Natural and mixed histories -/

/-- A typed value: an element of `C_q ∪ {⊥_q}` together with its type `q`. -/
abbrev TypedValue (C : Q → Type) : Type := Σ q, Option (C q)

/-- The type of the subterm that ends with the symbol `x`. -/
def symbolType : TSym S → Q
  | .inl a => a.1
  | .inr f => f.1

variable {S} in
open Classical in
/-- The value of the symbol `x` on the values of its operands: a name has its value, and a
constructor gives `f⁺`, which is undefined if an operand is undefined. -/
def applyTable (h : OperationTable S) (x : TSym S) (args : List (TypedValue C)) : TypedValue C :=
  match x with
  | .inl a => ⟨a.1, some a.2⟩
  | .inr f => ⟨f.1, if H : ∃ a : ∀ i, C (S.arg f.2 i),
      args = List.ofFn (fun i => (⟨S.arg f.2 i, some (a i)⟩ : TypedValue C))
      then h f.1 f.2 H.choose else none⟩

variable {S} in
/-- The values of the first `k` completed subterms of the string `w` in the history with the
donors `D`: if `D k = some c`, the representation of the subterm number `k` is replaced, after its
formation, by the representation of the donor value `c`, and all later acts use the replaced
value. Without donors it is the natural history. -/
def historyValues (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (w : List (TSym S)) :
    ℕ → List (TypedValue C)
  | 0 => []
  | k + 1 => match w[k]? with
    | none => historyValues h D w k
    | some x => historyValues h D w k ++
        [(D k).getD (applyTable h x ((operands S w k).filterMap ((historyValues h D w k)[·]?)))]

/-- The donors are consistent with the string `w`: a donor value has the type of the subterm that
it replaces. -/
def ConsistentDonors (D : ℕ → Option (TypedValue C)) (w : List (TSym S)) : Prop :=
  ∀ k x c, w[k]? = some x → D k = some c → c.1 = symbolType S x

/-- `e_c`: the unit code of the value `c`. -/
def unitCode [DecidableEq Q] [∀ q, DecidableEq (C q)] (c : TypedValue C) : TypedValue C → ℝ :=
  fun v => if v = c then 1 else 0

/-! ### Declared joint histories -/

/-- A declared history of constructors of the signature over the roles `V`. -/
structure DeclaredHistory (V : Type) [DecidableEq V] where
  roleType : V → Q
  length : ℕ
  live : ℕ → Finset V
  result : ℕ → V
  constructor : ∀ i, S.Op (roleType (result i))
  operand : ∀ i, Fin (S.arity (constructor i)) → V
  operand_type : ∀ i j, roleType (operand i j) = S.arg (constructor i) j
  operand_live : ∀ i < length, ∀ j, operand i j ∈ live i
  live_succ : ∀ i < length, live (i + 1) ⊆ insert (result i) (live i)
  result_fresh : ∀ i < length, ∀ k ≤ i, result i ∉ live k

namespace DeclaredHistory
variable {S} {V : Type} [DecidableEq V] (H : DeclaredHistory S V)

/-- `X_i`: the joint states of the roles that are live before step `i` (Definition 742). -/
abbrev State (i : ℕ) : Type := ∀ r : H.live i, Option (C (H.roleType r))

/-- The joint history of Definition 742 in which the constructors act by the table `h`. -/
def joint (h : OperationTable S) : JointHistory V (fun r => C (H.roleType r)) where
  length := H.length
  live := H.live
  arity i := S.arity (H.constructor i)
  operand := H.operand
  result := H.result
  op i a := h _ (H.constructor i) (fun j => H.operand_type i j ▸ a j)
  operand_live := H.operand_live
  live_succ := H.live_succ
  result_fresh := H.result_fresh

/-- `G_i` under the table `h`. -/
def step (h : OperationTable S) (i : ℕ) : H.State i → H.State (i + 1) := (H.joint h).step i

end DeclaredHistory

/-- The finite catalog of ambiguous manifestations, specified before the tables are chosen. Each
sign `z` is the start of a declared joint history and carries an initial joint mass. -/
structure MassCatalog where
  Kind : Type
  [kindFintype : Fintype Kind]
  [kindDecidable : DecidableEq Kind]
  Role : Kind → Type
  [roleDecidable : ∀ κ, DecidableEq (Role κ)]
  history : ∀ κ, DeclaredHistory S (Role κ)
  Sign : Type
  [signFintype : Fintype Sign]
  [signDecidable : DecidableEq Sign]
  kind : Sign → Kind
  mass : ∀ z, (history (kind z)).State 0 → ℝ

attribute [instance] MassCatalog.kindFintype MassCatalog.kindDecidable MassCatalog.roleDecidable
  MassCatalog.signFintype MassCatalog.signDecidable

/-- `X_i` of the declared history of the kind `κ`. -/
abbrev MassCatalog.State {S : P01.Signature.{0, 0, 0} Q C} (K : MassCatalog S) (κ : K.Kind)
    (i : ℕ) : Type := (K.history κ).State i

end Tables

section Finite
variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- The initial mass of every sign is nonnegative. Its sum is not fixed: the paper also admits
masses that are not normalized. -/
def MassCatalog.IsNonneg {S : P01.Signature.{0, 0, 0} Q C} (K : MassCatalog S) : Prop :=
  ∀ z x, 0 ≤ K.mass z x

/-- Donors of joint masses: in the history of the kind `κ` the mass before step `i` is replaced by
the given one. -/
abbrev MassDonors {S : P01.Signature.{0, 0, 0} Q C} (K : MassCatalog S) (κ : K.Kind) : Type :=
  ∀ i, Option (K.State κ i → ℝ)

/-- The donor masses are nonnegative. -/
def MassDonors.IsNonneg {S : P01.Signature.{0, 0, 0} Q C} {K : MassCatalog S} {κ : K.Kind}
    (D : MassDonors K κ) : Prop :=
  ∀ i m, D i = some m → ∀ x, 0 ≤ m x

/-- The donor masses belong to the compact domain of nonnegative masses with the sum at most `β`. -/
def MassDonors.IsBounded {S : P01.Signature.{0, 0, 0} Q C} {K : MassCatalog S} {κ : K.Kind}
    (β : ℝ) (D : MassDonors K κ) : Prop :=
  ∀ i m, D i = some m → (∀ x, 0 ≤ m x) ∧ ∑ x, m x ≤ β

/-- The joint masses `m_i` of the history with the donors `D`: `m_{i+1} = B_i m_i`, where `B_i`
is the matrix of the step operation, and a donor mass replaces the formed one. -/
def massValues {S : P01.Signature.{0, 0, 0} Q C} {K : MassCatalog S} (h : OperationTable S)
    (κ : K.Kind) (m₀ : K.State κ 0 → ℝ) (D : MassDonors K κ) : ∀ i, K.State κ i → ℝ
  | 0 => (D 0).getD m₀
  | i + 1 => (D (i + 1)).getD
      (fun t => ∑ s, stepMatrix ((K.history κ).step h i) t s * massValues h κ m₀ D i s)

/-! ### The law of the texts -/

/-- The common background of the diagnostic probes: the conditional law of the tokens other than
the answers after a question. It does not depend on a table. -/
structure Background where
  law : Q × List (TSym S) → TypedValue C → LSym S → ℝ
  nonneg : ∀ p s y, 0 ≤ law p s y
  sum_one : ∀ p s, ∑ y, law p s y = 1
  answers_zero : ∀ p s b, law p s (ansL S b) = 0

variable {S} in
/-- The law of the token after the question `?_s` when the term has the value `c`: the answers
"yes" and "no" have the common share `lam`, inside which "yes" has the probability `3/4` if `c = s`
and `1/4` otherwise, and the background has the share `1 - lam`. -/
def answerLaw (lam : ℝ) (G : Background S) (p : Q × List (TSym S)) (s c : TypedValue C) :
    LSym S → ℝ
  | .inr (.inr (.inl b)) => lam * ansProb (decide (c = s)) b
  | y => (1 - lam) * G.law p s y

/-- The realizations of a text: a term of length at most `M`, a question about its value and the
token after the question. -/
abbrev WitnessText (M : ℕ) : Type := Σ p : termFin S M, Option (C p.1.1) × LSym S

variable {S} in
/-- The text `t ?_s y EOS`; it ends at once if the token `y` after the question is `EOS`. -/
def witnessString {M : ℕ} (ω : WitnessText S M) : List (LSym S) :=
  ω.1.1.2.map Sum.inl ++ quesL S ω.1.1.1 ω.2.1 :: ω.2.2 ::
    (if ω.2.2 = eosL S then [] else [eosL S])

variable {S} in
/-- The law of the texts under the table `h`: the term and the question are equiprobable, and the
answer follows the value of the term under the table. -/
def witnessLaw {M : ℕ} (lam : ℝ) (G : Background S) (h : OperationTable S) (ω : WitnessText S M) :
    ℝ :=
  1 / (termFin S M).card * (1 / Fintype.card (Option (C ω.1.1.1))) *
    answerLaw lam G ω.1.1 ⟨ω.1.1.1, ω.2.1⟩ ⟨ω.1.1.1, valueOf h ω.1.1⟩ ω.2.2

/-! ### Risk -/

variable {S} in
/-- `ℓ(h; y)`: the sum of the negative logarithms of the conditional probabilities of the tokens
of one text under the law of the table `h`. -/
def tokenLoss {M : ℕ} (lam : ℝ) (G : Background S) (h : OperationTable S) (ω : WitnessText S M) :
    ℝ :=
  ∑ i : Fin (witnessString ω).length, -Real.log
    (contP (witnessLaw (M := M) lam G h) witnessString ((witnessString ω).take i)
      [(witnessString ω).get i])

variable {S} in
/-- `R(h) = E ℓ(h; Y)`, the expected risk under the law of the language. -/
def tableRisk (M : ℕ) (lam : ℝ) (G : Background S) (h : OperationTable S) : ℝ :=
  ∑ ω : WitnessText S M, witnessLaw lam G (languageTable S) ω * tokenLoss lam G h ω

/-- A row of the signature: a constructor with a tuple of its arguments. -/
abbrev SignatureRow : Type := Σ q, Σ f : S.Op q, ∀ i, C (S.arg f i)

/-- The mass of the diagnostic prefix `t_r ?_s` for the row `r` with its single-use term `t_r`. -/
def diagnosticMass (M : ℕ) (lam : ℝ) (G : Background S) (r : Σ r : SignatureRow S, Option (C r.1)) :
    ℝ :=
  cylP (witnessLaw (M := M) lam G (languageTable S)) witnessString
    ((useTerm S r.1.2.1 r.1.2.2).map Sum.inl ++ [quesL S r.1.1 r.2])

/-- `δ = μ_min λ log 3`, where `μ_min` is the smallest mass of a diagnostic prefix. -/
def riskGap (M : ℕ) (lam : ℝ) (G : Background S) : ℝ :=
  (⨅ r, diagnosticMass S M lam G r) * lam * Real.log 3

end Finite

/-! ### Empirical choice -/

open MeasureTheory ProbabilityTheory Filter in
/-- For independent identically distributed texts with the law `μ`, almost surely, from some
sample size on, every minimizer of the empirical risk equals `h₀`. -/
def EventuallySelects {T Ω : Type} (μ : Ω → ℝ) (loss : T → Ω → ℝ) (h₀ : T) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (Pr : Measure X) [IsProbabilityMeasure Pr] (Y : ℕ → X → Ω),
    (∀ j ω, MeasurableSet (Y j ⁻¹' {ω})) →
    iIndepFun (m := fun _ => (⊤ : MeasurableSpace Ω)) Y Pr →
    (∀ j ω, Pr.real (Y j ⁻¹' {ω}) = μ ω) →
    ∀ᵐ x ∂Pr, ∀ᶠ n : ℕ in atTop, ∀ h,
      (∀ h', (∑ j ∈ range n, loss h (Y j x)) / n ≤ (∑ j ∈ range n, loss h' (Y j x)) / n) → h = h₀

end
end LTIntRelease.LTInt.Ch8

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 LTIntRelease.Literature.ModernCausal
noncomputable section

/-! ### Runs with replaced representations -/

section Runs
variable {d : ℕ}

/-- Donor values of registers, by the number of layers already applied, the position and the
coordinate; `none` leaves the register as it was formed. -/
abbrev Replacement (d : ℕ) : Type := ℕ → ℕ → Fin d → Option ℝ

/-- The replacement of registers in the working states. -/
def replaceIn (r : ℕ → Fin d → Option ℝ) (u : Stream d) : Stream d :=
  fun i c => (r i c).getD (u i c)

/-- The states of the reference program (identity normalization, uniform causal averages and
residual ReLU layers) in which formed registers are replaced by the donor ones. All later layers
act on the replaced state. -/
def replacedRun (P : Program d) (r : Replacement d) (u : Stream d) : ℕ → Stream d
  | 0 => replaceIn (r 0) u
  | l + 1 => replaceIn (r (l + 1))
      (if h : l < P.depth then step (P.op ⟨l, h⟩) (replacedRun P r u l) else replacedRun P r u l)

/-- The replacement of registers in the physical states of the normalized profile. Coordinate `0`
is constant, and the working register `c` is stored in the coordinate `c + 1` with the scale `σ`. -/
def replaceInScaled (σ : ℝ) (r : ℕ → Fin d → Option ℝ) (x : Stream (d + 1)) : Stream (d + 1) :=
  fun i => Fin.cases (x i 0) (fun c => ((r i c).map (σ * ·)).getD (x i c.succ))

/-- The physical states of the dense profile with pre-RMSNorm, the constant `ε`, fixed RoPE and
SwiGLU layers that realizes the program `P` (Theorem 97), with the same replacements. `m` is the
common parameter of the scale and of the sharpness of the activation. -/
def normalizedRun {A O : Type} (P : Program d) (emb : A → Work d) (out : O → Fin d) (ε : ℝ)
    (he : 0 < ε) (m : ℕ) (r : Replacement d) (s : ℕ → A) : ℕ → Stream (d + 1)
  | 0 => replaceInScaled (BOSCode.q m) (r 0)
      (fun i => (Modern.modernStack P emb out ε he m).embed (s i))
  | l + 1 => replaceInScaled (BOSCode.q m) (r (l + 1))
      (if h : l < P.depth then
        (Modern.modernStack P emb out ε he m).block ⟨l, h⟩ (normalizedRun P emb out ε he m r s l)
      else normalizedRun P emb out ε he m r s l)

/-- The value of the working register `c` in a physical state. -/
def workingValue (m : ℕ) (x : Work (d + 1)) (c : Fin d) : ℝ := x c.succ / BOSCode.q m

end Runs

/-! ### The finite profile and its marked representations -/

section Profile
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}

/-- Input symbols: `none` is BOS, the others are the symbols of the language of the full signature
and the signs of the catalog. -/
abbrev InputSymbol (K : MassCatalog S) : Type := Option (LSym S ⊕ K.Sign)

/-- The input stream: BOS and then the string `w`. -/
def inputOf (K : MassCatalog S) (w : List (LSym S ⊕ K.Sign)) : ℕ → InputSymbol K
  | 0 => none
  | i + 1 => w[i]?

/-- The marked representations of the profile. -/
inductive Role (K : MassCatalog S) (M : ℕ) : Type
  /-- the block of the representation of the subterm that ends with the symbol number `k` -/
  | value (k : Fin M) (c : TypedValue C)
  /-- the actual reading of the block `k` before the act number `n` -/
  | reading (n : Fin (M + 1)) (k : Fin M) (c : TypedValue C)
  /-- the joint mass before step `i` of the declared history `κ` -/
  | mass (κ : K.Kind) (i : Fin ((K.history κ).length + 1)) (x : K.State κ i)

/-- A finite causal profile with a finite family of tables. The architecture, the embedding, the
attention layers, the syntactic selectors (the weights and the biases of the local layers) and the
marked registers are common. The operation table enters only the output coefficients of the local
layers, and only those that write the results of the operations: the values of the subterms and the
joint masses. -/
structure WitnessProfile (K : MassCatalog S) (M : ℕ) where
  width : ℕ
  depth : ℕ
  /-- the attention layers; `none` marks a local layer -/
  attention : Fin depth → Option (MeanSpec width)
  /-- the widths of the local layers -/
  localWidth : Fin depth → ℕ
  op : OperationTable S → Fin depth → Primitive width
  op_attention : ∀ h l F, attention l = some F → op h l = .mean F
  /-- the selectors of the local layers -/
  localW : ∀ l, Fin (localWidth l) → Work width
  localBias : ∀ l, Fin (localWidth l) → ℝ
  /-- the output coefficients of the local layers for each operation table -/
  localOut : OperationTable S → ∀ l, Fin width → Fin (localWidth l) → ℝ
  op_local : ∀ h l, attention l = none →
    op h l = .hinges ⟨localWidth l, localW l, localBias l, localOut h l⟩
  embedding : InputSymbol K → Work width
  /-- the coordinates read by the independent linear output -/
  output : LSym S → Fin width
  /-- the coordinates of the marked representations -/
  coord : Role K M → Fin width
  role : Fin width → Option (Role K M)
  role_eq_some : ∀ c r, role c = some r ↔ coord r = c
  /-- the output coordinates are not marked representations -/
  output_unmarked : ∀ y, role (output y) = none
  /-- the coefficients that write other registers than the values of the subterms and the joint
  masses do not depend on the table -/
  localOut_common : ∀ h h' l c, (∀ k v, role c ≠ some (.value k v)) →
    (∀ κ i x, role c ≠ some (.mass κ i x)) → localOut h l c = localOut h' l c
  /-- the number of layers after which a representation is formed -/
  valueLayer : Fin M → ℕ
  readingLayer : Fin (M + 1) → ℕ
  massLayer : ∀ κ, Fin ((K.history κ).length + 1) → ℕ
  valueLayer_le : ∀ k, valueLayer k ≤ depth
  massLayer_le : ∀ κ i, massLayer κ i ≤ depth
  /-- the act number `n` reads after all earlier acts and before its own result is formed -/
  value_before_reading : ∀ (k : Fin M) (n : Fin (M + 1)), k.castSucc < n →
    valueLayer k < readingLayer n
  reading_before_value : ∀ k : Fin M, readingLayer k.castSucc < valueLayer k
  /-- the readings are formed by standard attention: the causal average of the marked blocks -/
  reading_attention : ∀ n, ∃ (l : Fin depth) (F : MeanSpec width),
    readingLayer n = l + 1 ∧ attention l = some F ∧
      ∀ k c, F.W (coord (.reading n k c)) = Pi.single (coord (.value k c)) 1 ∧
        F.bias (coord (.reading n k c)) = 0

namespace WitnessProfile
variable {K : MassCatalog S} {M : ℕ} (W : WitnessProfile K M)

/-- The reference program for the table `h`. -/
def program (h : OperationTable S) : Program W.width := ⟨W.depth, W.op h⟩

variable [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- The replacement of marked representations: the block of the subterm number `k` is replaced
right after its formation, at its position `k + 1`, by the unit code of the donor value `D k`,
and the joint mass before step `i` is replaced by the donor mass at the position of the sign. -/
def replacement (D : ℕ → Option (TypedValue C)) (E : ∀ κ, MassDonors K κ) :
    Replacement W.width := fun l i c =>
  match W.role c with
  | some (.value k v) =>
      if l = W.valueLayer k ∧ i = k + 1 then (D k).map (fun c' => unitCode c' v) else none
  | some (.mass κ j x) =>
      if l = W.massLayer κ j ∧ i = 1 then (E κ j).map (fun m => m x) else none
  | _ => none

/-- The input of a text of the language. -/
def textInput (K : MassCatalog S) {M : ℕ} (ω : WitnessText S M) : ℕ → InputSymbol K :=
  inputOf K ((witnessString ω).map Sum.inl)

/-- The input of a natural ambiguous manifestation. -/
def signInput (K : MassCatalog S) (z : K.Sign) : ℕ → InputSymbol K := inputOf K [Sum.inr z]

/-- The states of the reference program on a text with the donors `D`. -/
def textRun (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M) :
    ℕ → Stream W.width :=
  replacedRun (W.program h) (W.replacement D (fun _ _ => none))
    (fun i => W.embedding (textInput K ω i))

/-- The states of the reference program on a sign with the donor masses `E`. -/
def signRun (h : OperationTable S) (E : ∀ κ, MassDonors K κ) (z : K.Sign) : ℕ → Stream W.width :=
  replacedRun (W.program h) (W.replacement (fun _ => none) E)
    (fun i => W.embedding (signInput K z i))

/-- The same run on a text in the normalized profile. -/
def normalizedTextRun (h : OperationTable S) (ε : ℝ) (he : 0 < ε) (m : ℕ)
    (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M) : ℕ → Stream (W.width + 1) :=
  normalizedRun (W.program h) W.embedding W.output ε he m (W.replacement D (fun _ _ => none))
    (textInput K ω)

/-- The same run on a sign in the normalized profile. -/
def normalizedSignRun (h : OperationTable S) (ε : ℝ) (he : 0 < ε) (m : ℕ)
    (E : ∀ κ, MassDonors K κ) (z : K.Sign) : ℕ → Stream (W.width + 1) :=
  normalizedRun (W.program h) W.embedding W.output ε he m (W.replacement (fun _ => none) E)
    (signInput K z)

/-- The logits of the normalized profile at the position `i` of a text with the donors `D`. -/
def normalizedLogits (h : OperationTable S) (ε : ℝ) (he : 0 < ε) (m : ℕ)
    (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M) (i : ℕ) : LSym S → ℝ :=
  (Modern.modernStack (W.program h) W.embedding W.output ε he m).readout
    (W.normalizedTextRun h ε he m D ω W.depth i)

end WitnessProfile
end Profile

section Properties
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- `c_0, c_1, …`: the values of the completed subterms of the term of a text in the history with
the donors `D`. -/
def textValues {M : ℕ} (h : OperationTable S) (D : ℕ → Option (TypedValue C))
    (ω : WitnessText S M) : List (TypedValue C) :=
  historyValues h D ω.1.1.2 ω.1.1.2.length

/-- The sum of the negative logarithms of the softmax probabilities of the tokens of `w`; the
logits at the position `i` predict the token number `i`. -/
def softmaxLoss (z : ℕ → LSym S → ℝ) (w : List (LSym S)) : ℝ :=
  ∑ i : Fin w.length, -Real.log (Real.exp (z i (w.get i)) / ∑ y, Real.exp (z i y))

namespace WitnessProfile
variable {K : MassCatalog S} {M : ℕ} (W : WitnessProfile K M)

/-- Item 1 of Theorem 758, "exact reference": on all natural and consistent mixed histories the
marked representations are formed exactly, are kept by all later layers and are read by standard
attention. -/
structure IsExact : Prop where
  /-- the representation of the subterm number `k` is `e_c`, where `c` is the value `f⁺` of its
  operands, or the donor value -/
  values : ∀ h D (ω : WitnessText S M), ConsistentDonors S D ω.1.1.2 → ∀ (k : Fin M) c,
    (textValues h D ω)[(k : ℕ)]? = some c → ∀ l, W.valueLayer k ≤ l → l ≤ W.depth → ∀ v,
      W.textRun h D ω l (k + 1) (W.coord (.value k v)) = unitCode c v
  /-- the later acts read precisely this representation, by the average over `i + 1` positions -/
  readings : ∀ h D (ω : WitnessText S M), ConsistentDonors S D ω.1.1.2 → ∀ (k : Fin M) c,
    (textValues h D ω)[(k : ℕ)]? = some c → ∀ n : Fin (M + 1), k.castSucc < n →
      ∀ i, (k : ℕ) + 1 ≤ i → i ≤ (witnessString ω).length → ∀ v,
        ((i : ℝ) + 1) * W.textRun h D ω (W.readingLayer n) i (W.coord (.reading n k v)) =
          unitCode c v
  /-- the output for a formed joint object is `B_i m_i` -/
  masses : ∀ h (E : ∀ κ, MassDonors K κ), (∀ κ, (E κ).IsNonneg) → ∀ z
    (i : Fin ((K.history (K.kind z)).length + 1)) l, W.massLayer _ i ≤ l → l ≤ W.depth → ∀ x,
      W.signRun h E z l 1 (W.coord (.mass _ i x)) = massValues h _ (K.mass z) (E _) i x

/-- The loss of one text in the normalized profile with the table `h`. -/
def normalizedLoss (ε : ℝ) (he : 0 < ε) (m : ℕ) (h : OperationTable S) (ω : WitnessText S M) : ℝ :=
  softmaxLoss (W.normalizedLogits h ε he m (fun _ => none) ω) (witnessString ω)

/-- `R̂(h)`: the expected risk of the normalized profile with the table `h`. -/
def normalizedRisk (lam : ℝ) (G : Background S) (ε : ℝ) (he : 0 < ε) (m : ℕ)
    (h : OperationTable S) : ℝ :=
  ∑ ω : WitnessText S M, witnessLaw lam G (languageTable S) ω * W.normalizedLoss ε he m h ω

/-- Item 3 of Theorem 758, "normalized profile", with the bound `β` of the donor masses, which
fixes the compact domain of the mixed histories, and the tolerance `η` for the states. -/
structure IsApproximated (lam : ℝ) (G : Background S) (ε : ℝ) (he : 0 < ε) (m : ℕ) (β η : ℝ) :
    Prop where
  /-- uniform approximation of all states on natural and mixed histories of texts -/
  text_close : ∀ h D (ω : WitnessText S M), ConsistentDonors S D ω.1.1.2 → ∀ l ≤ W.depth, ∀ i c,
    |workingValue m (W.normalizedTextRun h ε he m D ω l i) c - W.textRun h D ω l i c| ≤ η
  /-- the same for the joint masses -/
  sign_close : ∀ h (E : ∀ κ, MassDonors K κ), (∀ κ, (E κ).IsBounded β) → ∀ z,
    ∀ l ≤ W.depth, ∀ i c,
      |workingValue m (W.normalizedSignRun h ε he m E z l i) c - W.signRun h E z l i c| ≤ η
  /-- the risk of each table deviates by less than `δ/4`, if incorrect candidates exist -/
  risk_close : (∃ h, h ≠ languageTable S) → ∀ h,
    |W.normalizedRisk lam G ε he m h - tableRisk M lam G h| < riskGap S M lam G / 4
  /-- the empirical choice almost surely eventually yields the correct table -/
  selects : EventuallySelects (witnessLaw (M := M) lam G (languageTable S))
    (W.normalizedLoss ε he m) (languageTable S)
  /-- the discrete classes are preserved with a margin -/
  classes : ∀ h D (ω : WitnessText S M), ConsistentDonors S D ω.1.1.2 → ∀ (k : Fin M) c,
    (textValues h D ω)[(k : ℕ)]? = some c → ∀ l, W.valueLayer k ≤ l → l ≤ W.depth → ∀ v,
      (1 / 2 < workingValue m (W.normalizedTextRun h ε he m D ω l (k + 1)) (W.coord (.value k v)) ↔
        v = c)
  /-- the effects of substitutions remain distinguishable: "yes" is more probable than "no" after
  a question exactly when the question is about the value reached in the mixed history -/
  answers : ∀ h D (ω : WitnessText S M), ConsistentDonors S D ω.1.1.2 → ∀ c,
    (textValues h D ω).getLast? = some c →
      (W.normalizedLogits h ε he m D ω (ω.1.1.2.length + 1) (ansL S false) <
        W.normalizedLogits h ε he m D ω (ω.1.1.2.length + 1) (ansL S true) ↔
          c = ⟨ω.1.1.1, ω.2.1⟩)

end WitnessProfile
end Properties

end
end LTIntRelease.LTInt.Ch8
