/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Theorem 758, Lemma 759.
The definitions used in Theorem 758 are in `Section04/Definitions.lean`; the exact program and the
other helper statements are in the folder `Section04/Lemmas`. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Construction
import LTIntRelease.Chapter08.Section04.Lemmas.MassError

namespace LTIntRelease.LTInt.Ch8
open Finset
noncomputable section
universe u v

/-! ### Theorem 758. Existence and learning of the operations of the full signature -/

/-- Theorem 758. For each finite many-sorted partial algebra `S`, each bound `M` of the term length
that permits observation of all single-use terms and each finite catalog `K` of joint masses there
exists a single finite causal profile with the finite family of all operation tables. `lam` is the
common share of the answers "yes" and "no" in each diagnostic probe, and `G` is the background. -/
theorem full_signature_witness {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)
    [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
    [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)] (M : ℕ)
    (hM : ∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)), (P01R.useTerm S f a).length ≤ M)
    (K : MassCatalog S) (hK : K.IsNonneg) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (G : Background S) :
    ∃ W : WitnessProfile K M,
      -- 1. exact reference: the marked representations are formed, kept and read exactly on all
      -- natural and consistent mixed histories; the last one is the value of the whole term, and
      -- all rows of all constructors are covered by single-use terms
      (W.IsExact ∧
        (∀ h : OperationTable S, ∀ p ∈ P01R.termFin S M,
          (historyValues h (fun _ => none) p.2 p.2.length).getLast? = some ⟨p.1, valueOf h p⟩) ∧
        ∀ (h : OperationTable S) (q : Q) (f : S.Op q) (a : ∀ i, C (S.arg f i)),
          (q, P01R.useTerm S f a) ∈ P01R.termFin S M ∧
            valueOf h (q, P01R.useTerm S f a) = h q f a) ∧
      -- 2. the correct table is the unique minimum of the expected risk with the gap
      -- `δ = μ_min λ log 3`, and the empirical choice almost surely eventually yields it
      ((∀ h, h ≠ languageTable S → 0 < riskGap S M lam G ∧
          tableRisk M lam G (languageTable S) + riskGap S M lam G ≤ tableRisk M lam G h) ∧
        EventuallySelects (witnessLaw (M := M) lam G (languageTable S)) (tokenLoss lam G)
          (languageTable S)) ∧
      -- 3. the normalized profile with any `ε > 0` approximates the exact reference uniformly on
      -- the natural and mixed histories; `β` is any bound of the donor masses
      ∀ (ε : ℝ) (he : 0 < ε) (β η : ℝ), 0 < η →
        ∃ m : ℕ, W.IsApproximated lam G ε he m β η := by
  obtain ⟨B, hB⟩ := approximated_of_exact hM K h0 h1 G
  obtain ⟨W, hW, hO⟩ := exists_exact_profile K hK M lam G B
  refine ⟨W, ⟨hW, fun h p hp => ?_, fun h q f a => ⟨?_, valueOf_useTerm h f a⟩⟩,
    ⟨risk_gap hM h0 h1 G, eventually_selects_of_gap _ _ _ fun h hh => ?_⟩, hB W hW hO⟩
  · obtain ⟨⟨d⟩, -⟩ := (P01R.mem_termFin S).mp hp
    exact historyValues_root h d
  · exact (P01R.mem_termFin S).mpr ⟨⟨P01R.useTD S f a⟩, hM q f a⟩
  · have h2 := risk_gap hM h0 h1 G h hh
    unfold tableRisk at h2
    linarith [h2.1, h2.2]

/-! ### Lemma 759. Accumulation of the error of the joint mass -/

/-- Lemma 759. Accumulation of the error of the joint mass. `mh i` is the actually approximated
mass before step `i`, on the admissible joint states of the roles, and `ε (i + 1)` bounds the
local defect relative to `B_i m̂_i` on the actually reached input. -/
theorem mass_error_accumulation {V : Type u} [DecidableEq V] {C : V → Type v}
    [∀ r, Fintype (C r)] [∀ r, DecidableEq (C r)] (T : JointHistory V C)
    (m mh : ∀ i, T.State i → ℝ) (ε : ℕ → ℝ) (l : ℕ)
    (hm : ∀ i < l, ∀ t, m (i + 1) t = ∑ s, stepMatrix (T.step i) t s * m i s)
    (hmh : ∀ i < l, ∑ t, |mh (i + 1) t - ∑ s, stepMatrix (T.step i) t s * mh i s| ≤
      ε (i + 1)) :
    ∑ t, |mh l t - m l t| ≤ ∑ s, |mh 0 s - m 0 s| + ∑ i ∈ range l, ε (i + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have ih' := ih (fun i hi => hm i (by omega)) (fun i hi => hmh i (by omega))
    have h1 : ∀ t, mh (l + 1) t - m (l + 1) t =
        (mh (l + 1) t - ∑ s, stepMatrix (T.step l) t s * mh l s) +
          ∑ s, stepMatrix (T.step l) t s * (mh l s - m l s) := by
      intro t
      rw [hm l (by omega) t]
      simp only [mul_sub, sum_sub_distrib]
      ring
    calc ∑ t, |mh (l + 1) t - m (l + 1) t|
        ≤ ∑ t, (|mh (l + 1) t - ∑ s, stepMatrix (T.step l) t s * mh l s| +
            |∑ s, stepMatrix (T.step l) t s * (mh l s - m l s)|) :=
          sum_le_sum fun t _ => by rw [h1 t]; exact abs_add _ _
      _ ≤ ε (l + 1) + ∑ s, |mh l s - m l s| := by
          rw [sum_add_distrib]
          exact add_le_add (hmh l (by omega)) (mass_error_contraction _ _)
      _ ≤ ∑ s, |mh 0 s - m 0 s| + ∑ i ∈ range (l + 1), ε (i + 1) := by
          rw [sum_range_succ]
          linarith

end
end LTIntRelease.LTInt.Ch8
