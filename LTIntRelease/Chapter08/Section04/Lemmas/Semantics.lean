/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The action of one layer of the
exact program on named registers: which registers change, and the replacement. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Layers

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11
noncomputable section
set_option linter.unusedSectionVars false

section Semantics
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)

/-- The layer number `m` writes the register `r`. -/
def writesAt : ExReg K M → ℕ → Prop
  | .bos, _ => False
  | .tok _, _ => False
  | .pos, m => m = 0
  | .mark _ _, m => m = 1
  | .pre _ _, m => m = 2
  | .out _, m => m = 4 + 2 * M + exLm K
  | .role (.reading n _ _), m => m = 3 + 2 * (n : ℕ)
  | .role (.value k _), m => m = 4 + 2 * (k : ℕ)
  | .role (.mass _ j _), m => 1 ≤ (j : ℕ) ∧ m = 3 + 2 * M + j

/-! ### Reductions of the layer tables -/

theorem exAttn_zero : exAttn K M 0 = some (meanSpecOf K M (fPos K M)) := by simp [exAttn]

theorem exAttn_two : exAttn K M 2 = some (meanSpecOf K M (fPre K M)) := by simp [exAttn]

theorem exAttn_read {n : ℕ} (hn : n ≤ M) :
    exAttn K M (3 + 2 * n) = some (meanSpecOf K M (fRead K M n)) := by
  unfold exAttn
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have : (3 + 2 * n - 3) / 2 = n := by omega
  rw [this]

theorem exAttn_one : exAttn K M 1 = none := by simp [exAttn]

theorem exAttn_act {n : ℕ} (hn : n < M) : exAttn K M (4 + 2 * n) = none := by
  unfold exAttn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem exAttn_late {m : ℕ} (hm : 4 + 2 * M ≤ m) : exAttn K M m = none := by
  unfold exAttn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem exAttn_cases {m : ℕ} {F : MeanSpec (exWidth K M)} (h : exAttn K M m = some F) :
    (m = 0 ∧ F = meanSpecOf K M (fPos K M)) ∨ (m = 2 ∧ F = meanSpecOf K M (fPre K M)) ∨
      (3 ≤ m ∧ m % 2 = 1 ∧ m ≤ 3 + 2 * M ∧ F = meanSpecOf K M (fRead K M ((m - 3) / 2))) := by
  unfold exAttn at h
  split_ifs at h with h0 h2 h3
  · exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2, (Option.some.inj h).symm⟩)

variable (h : OperationTable S)

theorem exLocal_one : exLocal K M lam G B h 1 = markSpec K M := by
  rw [exLocal_eq, if_pos rfl]

theorem exLocal_act {n : ℕ} (hn : n < M) :
    exLocal K M lam G B h (4 + 2 * n) = actSpec K M h ⟨n, by omega⟩ := by
  rw [exLocal_eq, if_neg (by omega), dif_pos ⟨by omega, by omega, by omega⟩]
  congr 2
  omega

theorem exLocal_mass {i : ℕ} (hi : i < exLm K) :
    exLocal K M lam G B h (4 + 2 * M + i) = massSpec K M h i := by
  rw [exLocal_eq, if_neg (by omega), dif_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem exLocal_out : exLocal K M lam G B h (4 + 2 * M + exLm K) = outSpec K M lam G B := by
  rw [exLocal_eq, if_neg (by omega), dif_neg (by omega), if_neg (by omega)]

/-! ### One step of a run -/

variable (rep : Replacement (exWidth K M)) (s : ℕ → InputSymbol K)

/-- The value of the register `r` at the position `p` after `l` layers. -/
def exRun (l p : ℕ) (r : ExReg K M) : ℝ :=
  replacedRun ((exProfile K M lam G B).program h) rep (fun i => exEmb K M (s i)) l p (exEq K M r)

theorem exRun_zero (p : ℕ) (r : ExReg K M) :
    exRun K M lam G B h rep s 0 p r =
      (rep 0 p (exEq K M r)).getD (exEmb K M (s p) (exEq K M r)) := rfl

theorem exRun_succ {m : ℕ} (hm : m < exDepth K M) (p : ℕ) (r : ExReg K M) :
    exRun K M lam G B h rep s (m + 1) p r = (rep (m + 1) p (exEq K M r)).getD
      (step (exOp K M lam G B h m)
        (replacedRun ((exProfile K M lam G B).program h) rep (fun i => exEmb K M (s i)) m)
        p (exEq K M r)) := by
  have hm' : m < ((exProfile K M lam G B).program h).depth := hm
  show replacedRun _ _ _ (m + 1) p _ = _
  simp only [replacedRun, replaceIn, dif_pos hm']
  rfl

theorem step_mean_meanSpecOf (f : ExReg K M → Option (ExReg K M)) (u : Stream (exWidth K M))
    (i : ℕ) (r : ExReg K M) :
    step (.mean (meanSpecOf K M f)) u i (exEq K M r) = u i (exEq K M r) +
      (match f r with
        | some s' => mean i (fun t => u t (exEq K M s'))
        | none => 0) := by
  simp only [step, meanSpecOf, Equiv.symm_apply_apply]
  cases hf : f r with
  | none => simp [affineValue, mean]
  | some s' =>
    have : ∀ v : Work (exWidth K M), affineValue (Pi.single (exEq K M s') 1) 0 v =
        v (exEq K M s') := by
      intro v
      simp [affineValue, Pi.single_apply]
    simp only [this]

theorem exRun_mean {m : ℕ} (hm : m < exDepth K M) {f : ExReg K M → Option (ExReg K M)}
    (hf : exAttn K M m = some (meanSpecOf K M f)) (p : ℕ) (r : ExReg K M) :
    exRun K M lam G B h rep s (m + 1) p r = (rep (m + 1) p (exEq K M r)).getD
      (exRun K M lam G B h rep s m p r +
        (match f r with
          | some s' => mean p (fun t => exRun K M lam G B h rep s m t s')
          | none => 0)) := by
  rw [exRun_succ K M lam G B h rep s hm]
  have : exOp K M lam G B h m = .mean (meanSpecOf K M f) := by simp only [exOp, hf]
  rw [this, step_mean_meanSpecOf]
  rfl

theorem exRun_local {m : ℕ} (hm : m < exDepth K M) (hf : exAttn K M m = none) (p : ℕ)
    (r : ExReg K M) :
    exRun K M lam G B h rep s (m + 1) p r = (rep (m + 1) p (exEq K M r)).getD
      (exRun K M lam G B h rep s m p r +
        ∑ n, (exLocal K M lam G B h m).out (exEq K M r) n *
          hinge (affineValue ((exLocal K M lam G B h m).W n) ((exLocal K M lam G B h m).bias n)
            (replacedRun ((exProfile K M lam G B).program h) rep (fun i => exEmb K M (s i)) m
              p))) := by
  rw [exRun_succ K M lam G B h rep s hm]
  have : exOp K M lam G B h m = .hinges (exLocal K M lam G B h m) := by simp only [exOp, hf]
  rw [this]
  rfl

/-! ### Registers that a layer does not write -/

theorem markY_zero (r : ExReg K M) (hr : ¬ writesAt K M r 1) (x : MarkDesc K M) :
    markY K M x (exEq K M r) = 0 := by
  unfold markY
  rw [ofReg_apply]
  cases r <;> simp_all [writesAt]

theorem actY_zero (h : OperationTable S) (n : ℕ) (r : ExReg K M) (hr : ¬ writesAt K M r (4 + 2 * n))
    (x : ActDesc K M) : actY K M h n x (exEq K M r) = 0 := by
  unfold actY
  rw [ofReg_apply]
  cases r with
  | role ρ =>
    cases ρ with
    | value k v =>
      simp only [writesAt] at hr
      have : (k : ℕ) ≠ n := by omega
      simp [this]
    | _ => rfl
  | _ => rfl

theorem outY_zero (r : ExReg K M) (hr : ¬ writesAt K M r (4 + 2 * M + exLm K))
    (x : ActDesc K M) : outY K M lam G B x (exEq K M r) = 0 := by
  unfold outY
  rw [ofReg_apply]
  cases r <;> simp_all [writesAt]

theorem massOut_zero (h : OperationTable S) (i : ℕ) (r : ExReg K M)
    (hr : ¬ writesAt K M r (4 + 2 * M + i)) (n : MNeu K i) : massOut K M h i r n = 0 := by
  cases r with
  | role ρ =>
    cases ρ with
    | mass κ j t =>
      simp only [writesAt] at hr
      unfold massOut
      by_cases hj : (j : ℕ) = i + 1
      · exfalso; apply hr; omega
      · simp [hj]
    | _ => rfl
  | _ => rfl

theorem exRun_frame {m : ℕ} (hm : m < exDepth K M) (r : ExReg K M) (hr : ¬ writesAt K M r m)
    (p : ℕ) (hrep : rep (m + 1) p (exEq K M r) = none) :
    exRun K M lam G B h rep s (m + 1) p r = exRun K M lam G B h rep s m p r := by
  rcases hA : exAttn K M m with _ | F
  · rw [exRun_local K M lam G B h rep s hm hA, hrep]
    have hz : ∀ n, (exLocal K M lam G B h m).out (exEq K M r) n = 0 := by
      have hn0 : m ≠ 0 := by rintro rfl; simp [exAttn_zero] at hA
      have hn2 : m ≠ 2 := by rintro rfl; simp [exAttn_two] at hA
      have hn3 : ¬ (3 ≤ m ∧ m % 2 = 1 ∧ m ≤ 3 + 2 * M) := by
        intro h3
        have := exAttn_read K M (n := (m - 3) / 2) (by omega)
        have e : 3 + 2 * ((m - 3) / 2) = m := by omega
        rw [e] at this
        rw [hA] at this
        simp at this
      have hdepth : m < 5 + 2 * M + exLm K := hm
      rw [exLocal_eq]
      by_cases h1 : m = 1
      · rw [if_pos h1]
        subst h1
        exact (markSpec_spec K M).2 _ (markY_zero K M r hr)
      · rw [if_neg h1]
        by_cases h2 : m < 3 + 2 * M ∧ m % 2 = 0 ∧ 4 ≤ m
        · rw [dif_pos h2]
          have e : 4 + 2 * ((m - 4) / 2) = m := by omega
          refine (actSpec_spec K M h ⟨(m - 4) / 2, by omega⟩).2 _
            (fun x => actY_zero K M h _ r ?_ x)
          show ¬ writesAt K M r (4 + 2 * ((m - 4) / 2))
          rw [e]; exact hr
        · rw [dif_neg h2]
          by_cases h3 : m < 4 + 2 * M + exLm K
          · rw [if_pos h3]
            intro n
            have e : 4 + 2 * M + (m - (4 + 2 * M)) = m := by omega
            simp only [massSpec, Equiv.symm_apply_apply]
            apply massOut_zero
            rw [e]; exact hr
          · rw [if_neg h3]
            have e : m = 4 + 2 * M + exLm K := by omega
            subst e
            exact (outSpec_spec K M lam G B).2 _
              (fun x => outY_zero K M lam G B r hr x)
    simp [hz]
  · rcases exAttn_cases K M hA with ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, h3', h3'', rfl⟩
    · subst h0
      have : fPos K M r = none := by cases r <;> simp_all [fPos, writesAt]
      rw [exRun_mean K M lam G B h rep s hm hA, hrep]
      simp [this]
    · subst h2
      have : fPre K M r = none := by cases r <;> simp_all [fPre, writesAt]
      rw [exRun_mean K M lam G B h rep s hm hA, hrep]
      simp [this]
    · have : fRead K M ((m - 3) / 2) r = none := by
        cases r with
        | role ρ =>
          cases ρ with
          | reading n' k c =>
            simp only [fRead, writesAt] at hr ⊢
            rw [if_neg]
            omega
          | _ => rfl
        | _ => rfl
      rw [exRun_mean K M lam G B h rep s hm hA, hrep]
      simp [this]

theorem exRun_mean' {m m' : ℕ} (hm' : m' = m + 1) (hm : m < exDepth K M)
    {f : ExReg K M → Option (ExReg K M)} (hf : exAttn K M m = some (meanSpecOf K M f)) (p : ℕ)
    (r : ExReg K M) :
    exRun K M lam G B h rep s m' p r = (rep m' p (exEq K M r)).getD
      (exRun K M lam G B h rep s m p r +
        (match f r with
          | some s' => mean p (fun t => exRun K M lam G B h rep s m t s')
          | none => 0)) := by
  subst hm'
  exact exRun_mean K M lam G B h rep s hm hf p r

theorem exRun_local' {m m' : ℕ} (hm' : m' = m + 1) (hm : m < exDepth K M)
    (hf : exAttn K M m = none) (p : ℕ) (r : ExReg K M) :
    exRun K M lam G B h rep s m' p r = (rep m' p (exEq K M r)).getD
      (exRun K M lam G B h rep s m p r +
        ∑ n, (exLocal K M lam G B h m).out (exEq K M r) n *
          hinge (affineValue ((exLocal K M lam G B h m).W n) ((exLocal K M lam G B h m).bias n)
            (replacedRun ((exProfile K M lam G B).program h) rep (fun i => exEmb K M (s i)) m
              p))) := by
  subst hm'
  exact exRun_local K M lam G B h rep s hm hf p r

end Semantics

end
end LTIntRelease.LTInt.Ch8
