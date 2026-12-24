/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The registers of the exact
program of Theorem 758, the embedding and the codes of the declared states of the table layers. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Approximation
import LTIntRelease.Chapter08.Section04.Lemmas.TableLayer

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11
noncomputable section
set_option linter.unusedSectionVars false

section Registers
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- The tokens of the input: the symbols of the language and the signs. -/
abbrev ExTok (K : MassCatalog S) : Type := LSym S ⊕ K.Sign

/-- The registers of the exact program. -/
inductive ExReg (K : MassCatalog S) (M : ℕ) : Type
  | bos
  | pos
  | tok (a : ExTok K)
  | mark (j : Fin (M + 3)) (a : ExTok K)
  | pre (j : Fin (M + 3)) (a : ExTok K)
  | role (r : Role K M)
  | out (y : LSym S)

variable (K : MassCatalog S) (M : ℕ)

instance exRole_finite : Finite (Role K M) := by
  let f : ((Fin M × TypedValue C) ⊕ (Fin (M + 1) × Fin M × TypedValue C) ⊕
      (Σ κ : K.Kind, Σ i : Fin ((K.history κ).length + 1), K.State κ i)) → Role K M :=
    fun x => match x with
    | .inl (k, c) => .value k c
    | .inr (.inl (n, k, c)) => .reading n k c
    | .inr (.inr ⟨κ, i, x⟩) => .mass κ i x
  refine Finite.of_surjective f ?_
  intro r
  cases r with
  | value k c => exact ⟨.inl (k, c), rfl⟩
  | reading n k c => exact ⟨.inr (.inl (n, k, c)), rfl⟩
  | mass κ i x => exact ⟨.inr (.inr ⟨κ, i, x⟩), rfl⟩

instance exReg_finite : Finite (ExReg K M) := by
  let f : (Unit ⊕ Unit ⊕ ExTok K ⊕ (Fin (M + 3) × ExTok K) ⊕ (Fin (M + 3) × ExTok K) ⊕
      Role K M ⊕ LSym S) → ExReg K M :=
    fun x => match x with
    | .inl _ => .bos
    | .inr (.inl _) => .pos
    | .inr (.inr (.inl a)) => .tok a
    | .inr (.inr (.inr (.inl (j, a)))) => .mark j a
    | .inr (.inr (.inr (.inr (.inl (j, a))))) => .pre j a
    | .inr (.inr (.inr (.inr (.inr (.inl r))))) => .role r
    | .inr (.inr (.inr (.inr (.inr (.inr y))))) => .out y
  refine Finite.of_surjective f ?_
  intro r
  cases r with
  | bos => exact ⟨.inl (), rfl⟩
  | pos => exact ⟨.inr (.inl ()), rfl⟩
  | tok a => exact ⟨.inr (.inr (.inl a)), rfl⟩
  | mark j a => exact ⟨.inr (.inr (.inr (.inl (j, a)))), rfl⟩
  | pre j a => exact ⟨.inr (.inr (.inr (.inr (.inl (j, a))))), rfl⟩
  | role r => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl r))))), rfl⟩
  | out y => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr y))))), rfl⟩

/-- The number of registers. -/
def exWidth : ℕ := Nat.card (ExReg K M)

/-- The numbering of the registers. -/
def exEq : ExReg K M ≃ Fin (exWidth K M) := Finite.equivFin _

/-- A working state from the values of the registers. -/
def ofReg (f : ExReg K M → ℝ) : Work (exWidth K M) := fun c => f ((exEq K M).symm c)

theorem ofReg_apply (f : ExReg K M → ℝ) (r : ExReg K M) : ofReg K M f (exEq K M r) = f r := by
  simp [ofReg]

/-- The marked representation that stands at the coordinate `c`, if any. -/
def exRole (c : Fin (exWidth K M)) : Option (Role K M) :=
  match (exEq K M).symm c with
  | .role r => some r
  | _ => none

theorem exRole_exEq (r : ExReg K M) : exRole K M (exEq K M r) =
    match r with
    | .role ρ => some ρ
    | _ => none := by
  unfold exRole
  rw [Equiv.symm_apply_apply]

/-- The initial mass of the sign `z` as a function of a joint state of the kind `κ` at the step
`i`: it is the catalog mass when `κ` is the kind of `z` and `i = 0`, and zero otherwise. -/
def massAt (z : K.Sign) (κ : K.Kind) (i : ℕ) (x : K.State κ i) : ℝ :=
  if h : κ = K.kind z ∧ i = 0 then
    K.mass z (cast (by rw [h.1, h.2]) x)
  else 0

theorem massAt_self (z : K.Sign) (x : K.State (K.kind z) 0) : massAt K z (K.kind z) 0 x =
    K.mass z x := by
  simp [massAt]

/-- The embedding of the input symbols. -/
def exEmb : InputSymbol K → Work (exWidth K M)
  | none => ofReg K M (fun r => match r with | .bos => 1 | _ => 0)
  | some a => ofReg K M (fun r => match r with
      | .tok b => if b = a then 1 else 0
      | .role (.mass κ i x) => (match a with | .inr z => massAt K z κ i x | .inl _ => 0)
      | _ => 0)

/-! ### The codes of the declared states -/

/-- The prefixes of the input of length at most `M + 3`. -/
abbrev ExPre : Type := ↥{l : List (ExTok K) | l.length ≤ M + 3}

/-- A partial assignment of values to the subterms. -/
abbrev ExAsg (_K : MassCatalog S) (M : ℕ) : Type := Fin M → Option (TypedValue C)

/-- The selected registers of the mark layer: the position and the current token. -/
abbrev MarkSel : Type := Unit ⊕ ExTok K

/-- The coordinates of the selected registers of the mark layer. -/
def markSel : MarkSel K → Fin (exWidth K M)
  | .inl _ => exEq K M .pos
  | .inr a => exEq K M (.tok a)

/-- The declared states of the mark layer: the position and the current token (`none` is BOS). -/
abbrev MarkDesc : Type := Fin (M + 4) × Option (ExTok K)

/-- The code of a declared state of the mark layer. -/
def markCode : MarkDesc K M → MarkSel K → ℝ
  | (i, _), .inl _ => 1 / ((i : ℕ) + 1 : ℝ)
  | (_, b), .inr a => if b = some a then 1 else 0

/-- The selected registers of the act layers: the position, the raw prefix and the readings. -/
abbrev ActSel : Type := Unit ⊕ (Fin (M + 3) × ExTok K) ⊕ (Fin M × TypedValue C)

/-- The coordinates of the selected registers of the layer that reads the act `n`. -/
def actSel (n : Fin (M + 1)) : ActSel K M → Fin (exWidth K M)
  | .inl _ => exEq K M .pos
  | .inr (.inl (j, a)) => exEq K M (.pre j a)
  | .inr (.inr (k, c)) => exEq K M (.role (.reading n k c))

/-- The declared states of the act layers: the raw prefix and the assignment that is read. -/
abbrev ActDesc : Type := ExPre K M × ExAsg K M

/-- The code of a declared state of the act layers. -/
def actCode : ActDesc K M → ActSel K M → ℝ
  | (w, _), .inl _ => 1 / ((w.1.length : ℝ) + 1)
  | (w, _), .inr (.inl (j, a)) =>
      if w.1[(j : ℕ)]? = some a then 1 / ((w.1.length : ℝ) + 1) else 0
  | (w, g), .inr (.inr (k, c)) => if g k = some c then 1 / ((w.1.length : ℝ) + 1) else 0

end Registers

/-- A conditional sum with a positive value determines the condition. -/
theorem ex_ite_iff {P P' : Prop} [Decidable P] [Decidable P'] {r : ℝ} (hr : 0 < r)
    (h : (if P then r else 0) = if P' then r else 0) : P ↔ P' := by
  by_cases hp : P <;> by_cases hp' : P'
  · exact iff_of_true hp hp'
  · rw [if_pos hp, if_neg hp'] at h; exact absurd h hr.ne'
  · rw [if_neg hp, if_pos hp'] at h; exact absurd h hr.ne
  · exact iff_of_false hp hp'

theorem ex_inv_succ_inj {a b : ℕ} (h : 1 / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1)) : a = b := by
  rw [one_div, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
  exact h

section Injective
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ)

theorem markCode_inj {x x' : MarkDesc K M} (h : markCode K M x = markCode K M x') : x = x' := by
  obtain ⟨i, b⟩ := x
  obtain ⟨i', b'⟩ := x'
  have h1 := congrFun h (.inl ())
  simp only [markCode] at h1
  have hi : i = i' := Fin.ext (ex_inv_succ_inj h1)
  subst hi
  refine congrArg _ (Option.ext fun a => ?_)
  have h2 := congrFun h (.inr a)
  simp only [markCode] at h2
  exact ex_ite_iff one_pos h2

theorem actCode_inj {x x' : ActDesc K M} (h : actCode K M x = actCode K M x') : x = x' := by
  obtain ⟨⟨w, hw⟩, g⟩ := x
  obtain ⟨⟨w', hw'⟩, g'⟩ := x'
  have h1 := congrFun h (.inl ())
  simp only [actCode] at h1
  have hl : w.length = w'.length := ex_inv_succ_inj h1
  have hpos : (0 : ℝ) < 1 / ((w.length : ℝ) + 1) := by positivity
  have hw2 : w = w' := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < M + 3
    · refine Option.ext fun a => ?_
      have h2 := congrFun h (.inr (.inl (⟨j, hj⟩, a)))
      simp only [actCode] at h2
      rw [← hl] at h2
      exact ex_ite_iff hpos h2
    · have e1 : w[j]? = none := List.getElem?_eq_none (by simp only [Set.mem_setOf_eq] at hw; omega)
      have e2 : w'[j]? = none :=
        List.getElem?_eq_none (by simp only [Set.mem_setOf_eq] at hw'; omega)
      rw [e1, e2]
  subst hw2
  have hg : g = g' := by
    funext k
    refine Option.ext fun c => ?_
    have h2 := congrFun h (.inr (.inr (k, c)))
    simp only [actCode] at h2
    exact ex_ite_iff hpos h2
  subst hg
  rfl

end Injective

end
end LTIntRelease.LTInt.Ch8
