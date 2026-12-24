/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Item 1 (the joint masses) of
Theorem 758 for the exact program: the run of the program on a sign. Only the nonnegativity of
the initial masses and of the donor masses is used, never that they sum to one. -/
import LTIntRelease.Chapter08.Section04.Lemmas.TextExact

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 WitnessProfile
noncomputable section
set_option linter.unusedSectionVars false

section Masses
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)
variable (h : OperationTable S) (E : ∀ κ, MassDonors K κ) (z : K.Sign)

/-- Nonnegativity of the joint masses: the step matrices are nonnegative. -/
theorem massValues_nonneg {κ : K.Kind} (m₀ : K.State κ 0 → ℝ) (D : MassDonors K κ)
    (hm₀ : ∀ x, 0 ≤ m₀ x) (hD : ∀ i m, D i = some m → ∀ x, 0 ≤ m x) :
    ∀ i x, 0 ≤ massValues h κ m₀ D i x
  | 0, x => by
    simp only [massValues]
    cases hd : D 0 with
    | none => simpa using hm₀ x
    | some m => simpa using hD 0 m hd x
  | i + 1, x => by
    simp only [massValues]
    cases hd : D (i + 1) with
    | none =>
      simp only [Option.getD_none]
      refine Finset.sum_nonneg (fun s _ => mul_nonneg ?_ (massValues_nonneg m₀ D hm₀ hD i s))
      unfold stepMatrix
      split_ifs <;> norm_num
    | some m => simpa using hD (i + 1) m hd x

/-- The replacement of the sign runs with the donor masses `E`. -/
def repS : Replacement (exWidth K M) :=
  (exProfile K M lam G B).replacement (fun _ => none) E

theorem repS_apply (l p : ℕ) (r : ExReg K M) :
    repS K M lam G B E l p (exEq K M r) =
      match r with
      | .role (.mass κ j x) =>
          if l = exMassLayer K M κ j ∧ p = 1 then (E κ j).map (fun m => m x) else none
      | _ => none := by
  unfold repS WitnessProfile.replacement
  have hr : (exProfile K M lam G B).role (exEq K M r) = match r with
      | .role ρ => some ρ
      | _ => none := exRole_exEq K M r
  simp only [hr]
  cases r with
  | role ρ => cases ρ <;> simp [exProfile]
  | _ => rfl

theorem repS_mass (l p : ℕ) (κ : K.Kind) (j : Fin ((K.history κ).length + 1))
    (x : K.State κ j) :
    repS K M lam G B E l p (exEq K M (.role (.mass κ j x))) =
      if l = exMassLayer K M κ j ∧ p = 1 then (E κ j).map (fun m => m x) else none :=
  repS_apply K M lam G B E l p _

theorem massOut_mass (h : OperationTable S) (i : ℕ) (κ' : K.Kind)
    (j : Fin ((K.history κ').length + 1)) (t : K.State κ' j) (n : MNeu K i) :
    massOut K M h i (.role (.mass κ' j t)) n =
      if hκ : n.1 = κ' then
        (if hj : (j : ℕ) = i + 1 then
          stepMatrix ((K.history κ').step h i) (hj ▸ t) (hκ ▸ n.2) else 0)
      else 0 := rfl

/-- The value of the register `r` at the position `1` after `l` layers of the run on a sign. -/
def SR (l : ℕ) (r : ExReg K M) : ℝ :=
  exRun K M lam G B h (repS K M lam G B E) (signInput K z) l 1 r

theorem SR_const (r : ExReg K M) {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ exDepth K M)
    (hw : ∀ m, l ≤ m → m < l' → ¬ writesAt K M r m)
    (hrep : ∀ m, l < m → m ≤ l' → repS K M lam G B E m 1 (exEq K M r) = none) :
    SR K M lam G B h E z l' r = SR K M lam G B h E z l r := by
  induction l', hll using Nat.le_induction with
  | base => rfl
  | succ l' hl ih =>
    have := ih (by omega) (fun m h1 h2 => hw m h1 (by omega))
      (fun m h1 h2 => hrep m h1 (by omega))
    rw [← this]
    exact exRun_frame K M lam G B h _ _ (by omega) r (hw l' hl (by omega)) 1
      (hrep (l' + 1) (by omega) le_rfl)

theorem exMassLayer_zero (κ : K.Kind) (hi : 0 < (K.history κ).length + 1) :
    exMassLayer K M κ ⟨0, hi⟩ = 0 := by
  simp [exMassLayer]

theorem exMassLayer_succ (κ : K.Kind) (i : ℕ) (hi : i + 1 < (K.history κ).length + 1) :
    exMassLayer K M κ ⟨i + 1, hi⟩ = 4 + 2 * M + i + 1 := by
  unfold exMassLayer
  rw [if_neg (by simp)]
  rfl

/-- The register of a mass after the step zero is zero before its formation. -/
theorem SR_before (κ : K.Kind) (i : ℕ) (hi : i + 1 < (K.history κ).length + 1)
    (x : K.State κ (i + 1)) {l : ℕ} (hl : l ≤ 4 + 2 * M + i) :
    SR K M lam G B h E z l (.role (.mass κ ⟨i + 1, hi⟩ x)) = 0 := by
  have hLm := le_exLm K κ
  have hl' : l ≤ exDepth K M := by unfold exDepth; omega
  have hML := exMassLayer_succ K M κ i hi
  rw [SR_const K M lam G B h E z (.role (.mass κ ⟨i + 1, hi⟩ x)) (Nat.zero_le l) hl'
    (fun m _ hm => by simp only [writesAt]; omega)
    (fun m h1 h2 => by
      rw [repS_mass, if_neg (by omega)])]
  unfold SR
  rw [exRun_zero, repS_mass, if_neg (by omega)]
  show exEmb K M (some (.inr z)) (exEq K M (.role (.mass κ ⟨i + 1, hi⟩ x))) = 0
  rw [exEmb_mass_sign]
  unfold massAt
  rw [dif_neg (by simp)]

theorem SR_keep (κ : K.Kind) (j : Fin ((K.history κ).length + 1)) (x : K.State κ j) {l l' : ℕ}
    (hl : exMassLayer K M κ j ≤ l) (hll : l ≤ l') (hl' : l' ≤ exDepth K M) :
    SR K M lam G B h E z l' (.role (.mass κ j x)) = SR K M lam G B h E z l (.role (.mass κ j x)) := by
  refine SR_const K M lam G B h E z _ hll hl' (fun m h1 h2 => ?_) (fun m h1 h2 => ?_)
  · simp only [writesAt]
    unfold exMassLayer at hl
    split_ifs at hl with h0
    · omega
    · omega
  · rw [repS_mass, if_neg (by omega)]

theorem massW_affine (κ : K.Kind) (i : ℕ) (hi : i < (K.history κ).length + 1)
    (x : K.State κ i) (u : Work (exWidth K M)) :
    affineValue (massW K M κ i x) 0 u = u (exEq K M (.role (.mass κ ⟨i, hi⟩ x))) := by
  unfold massW affineValue
  rw [dif_pos hi]
  simp [Pi.single_apply]

theorem mass_sum (κ : K.Kind) (i : ℕ) (hi : i < (K.history κ).length)
    (t : K.State κ (i + 1)) (u : Work (exWidth K M))
    (hu : ∀ s : K.State κ i, 0 ≤ u (exEq K M (.role (.mass κ ⟨i, by omega⟩ s)))) :
    ∑ n, (massSpec K M h i).out (exEq K M (.role (.mass κ ⟨i + 1, by omega⟩ t))) n *
        hinge (affineValue ((massSpec K M h i).W n) ((massSpec K M h i).bias n) u) =
      ∑ s, stepMatrix ((K.history κ).step h i) t s *
        u (exEq K M (.role (.mass κ ⟨i, by omega⟩ s))) := by
  unfold massSpec
  dsimp only
  refine (Fintype.sum_equiv (Fintype.equivFin (MNeu K i)).symm _
    (fun a => massOut K M h i (.role (.mass κ ⟨i + 1, by omega⟩ t)) a *
      hinge (affineValue (massW K M a.1 i a.2) 0 u)) (fun n => ?_)).trans ?_
  · rw [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single κ]
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    have hu' := hu s
    have hκ : (⟨κ, s⟩ : MNeu K i).1 = κ := rfl
    have hj : ((⟨i + 1, by omega⟩ : Fin ((K.history κ).length + 1)) : ℕ) = i + 1 := rfl
    rw [massOut_mass, dif_pos hκ, dif_pos hj, massW_affine K M κ i (by omega) s u,
      hinge, max_eq_right hu']
  · intro κ' _ hne
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [massOut_mass, dif_neg (show (⟨κ', s⟩ : MNeu K i).1 ≠ κ from hne), zero_mul]
  · intro hκ
    exact absurd (Finset.mem_univ κ) hκ

/-- The formation of the step `i + 1` from the step `i`. -/
theorem SR_step (κ : K.Kind) (i : ℕ) (hi : i < (K.history κ).length)
    (hnn : ∀ s : K.State κ i, 0 ≤ SR K M lam G B h E z (4 + 2 * M + i)
      (.role (.mass κ ⟨i, by omega⟩ s))) (t : K.State κ (i + 1)) :
    SR K M lam G B h E z (4 + 2 * M + i + 1) (.role (.mass κ ⟨i + 1, by omega⟩ t)) =
      ((E κ (i + 1)).map (fun m => m t)).getD
        (∑ s, stepMatrix ((K.history κ).step h i) t s *
          SR K M lam G B h E z (4 + 2 * M + i) (.role (.mass κ ⟨i, by omega⟩ s))) := by
  have hLm := le_exLm K κ
  have hm : 4 + 2 * M + i < exDepth K M := by unfold exDepth; omega
  have hi' : i < exLm K := by omega
  have hML := exMassLayer_succ K M κ i (by omega : i + 1 < (K.history κ).length + 1)
  have hz := SR_before K M lam G B h E z κ i (by omega : i + 1 < (K.history κ).length + 1) t
    (le_refl (4 + 2 * M + i))
  unfold SR at hz ⊢
  rw [exRun_local' K M lam G B h _ _ (m := 4 + 2 * M + i) rfl hm (exAttn_late K M (by omega)) 1,
    exLocal_mass K M lam G B h hi', repS_mass, if_pos ⟨hML.symm, rfl⟩, hz, zero_add]
  rw [mass_sum K M h κ i hi t _ hnn]
  rfl

theorem exact_masses_aux (hK0 : ∀ x, 0 ≤ K.mass z x)
    (hE0 : ∀ i m, E (K.kind z) i = some m → ∀ x, 0 ≤ m x) :
    ∀ (i : ℕ) (hi : i < (K.history (K.kind z)).length + 1) (x : K.State (K.kind z) i),
      SR K M lam G B h E z (exMassLayer K M (K.kind z) ⟨i, hi⟩)
        (.role (.mass (K.kind z) ⟨i, hi⟩ x)) =
        massValues h (K.kind z) (K.mass z) (E (K.kind z)) i x := by
  intro i
  induction i with
  | zero =>
    intro hi x
    have h0 := exMassLayer_zero K M (K.kind z) hi
    rw [h0]
    unfold SR
    rw [exRun_zero, repS_mass, if_pos ⟨h0.symm, rfl⟩]
    show ((E (K.kind z) 0).map (fun m => m x)).getD
      (exEmb K M (some (.inr z)) (exEq K M (.role (.mass (K.kind z) ⟨0, hi⟩ x)))) = _
    rw [exEmb_mass_sign]
    have e : massAt K z (K.kind z) 0 x = K.mass z x := massAt_self K z x
    simp only [massValues]
    cases hd : E (K.kind z) 0 with
    | none => simpa using e
    | some m => simp
  | succ i ih =>
    intro hi x
    have hLm := le_exLm K (K.kind z)
    have hi1 : i < (K.history (K.kind z)).length := by omega
    have hdep : 4 + 2 * M + i ≤ exDepth K M := by unfold exDepth; omega
    have hIH : ∀ s : K.State (K.kind z) i,
        SR K M lam G B h E z (4 + 2 * M + i) (.role (.mass (K.kind z) ⟨i, by omega⟩ s)) =
          massValues h (K.kind z) (K.mass z) (E (K.kind z)) i s := by
      intro s
      rw [← ih (by omega) s]
      refine SR_keep K M lam G B h E z (K.kind z) ⟨i, by omega⟩ s (le_refl _) ?_ hdep
      show (if i = 0 then 0 else 4 + 2 * M + i) ≤ 4 + 2 * M + i
      split_ifs <;> omega
    have hnn : ∀ s : K.State (K.kind z) i,
        0 ≤ SR K M lam G B h E z (4 + 2 * M + i) (.role (.mass (K.kind z) ⟨i, by omega⟩ s)) := by
      intro s
      rw [hIH s]
      exact massValues_nonneg K h (K.mass z) (E (K.kind z)) hK0 hE0 i s
    rw [exMassLayer_succ K M (K.kind z) i hi,
      SR_step K M lam G B h E z (K.kind z) i hi1 hnn x]
    simp only [massValues]
    cases hd : E (K.kind z) (i + 1) with
    | none => simp [hIH]
    | some m => simp

/-- The joint masses of a sign are formed exactly and kept by all later layers. -/
theorem exact_masses (hK0 : ∀ x, 0 ≤ K.mass z x)
    (hE0 : ∀ i m, E (K.kind z) i = some m → ∀ x, 0 ≤ m x)
    (i : Fin ((K.history (K.kind z)).length + 1)) (x : K.State (K.kind z) i) {l : ℕ}
    (hl1 : exMassLayer K M (K.kind z) i ≤ l) (hl2 : l ≤ exDepth K M) :
    SR K M lam G B h E z l (.role (.mass (K.kind z) i x)) =
      massValues h (K.kind z) (K.mass z) (E (K.kind z)) i x := by
  rw [SR_keep K M lam G B h E z (K.kind z) i x (le_refl _) hl1 hl2]
  exact exact_masses_aux K M lam G B h E z hK0 hE0 i i.isLt x

end Masses

end
end LTIntRelease.LTInt.Ch8
