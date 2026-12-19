/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernFiniteIdeal

namespace LTIntRelease.Literature.ModernCausal.S4R
open scoped BigOperators
open Classical DenseHeads DenseDecoder FiniteReference ProgramSimulation
  ReferenceBlocks LocalMaps FiniteIdeal
noncomputable section

variable {A O : Type} [Fintype A] [Fintype O]
  [DecidableEq A] [DecidableEq O] [Nonempty A] [Nonempty O]

-- Resource accounting for the existing four-block construction.
theorem residual_dim (k : ℕ) :
    dim A O k + 1 = Fintype.card A + 3 +
      2 * (k * Fintype.card A) + Fintype.card O := by
  simp [dim, Reg, Tag] <;> omega

theorem tag_width (k : ℕ) :
    (tagFF (A:=A) (O:=O) k).width = 3 * (k * Fintype.card A) := by
  simp [tagFF, ffFrom, Tag, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem decode_width {k : ℕ} (D : Finset (List A)) (hD : ValidTable D k)
    (f : List A → O) (g : A → O) :
    (decodeFF D hD f g).width = Fintype.card A + D.card := by
  simp [decodeFF, ffFrom]

theorem compile_one_head {d : ℕ} (P : Program d) (e : A → V d)
    (r : O → Fin d) (ε : ℝ) (he : 0 < ε) (m : ℕ) (l : Fin P.depth) :
    ((compileModel P e r ε he m).blocks l).count = 1 := by
  change (compileOp (P.op l) ε (BOSCode.q m) (Hardy.N m) he).count = 1
  cases P.op l <;> rfl

-- Use the explicit witness, not an existential arbitrary model.
def refModel (D : Finset (List A)) (hD : ∀ p ∈ D, 0 < p.length)
    (f : List A → O) (g : A → O) (ε : ℝ) (he : 0 < ε) (m : ℕ) :
    Model (Option A) O (dim A O (tableBound D)+1) :=
  compileModel (refProgram D (table_valid D hD) f g)
    (embedding (O:=O) (tableBound D))
    (fun b => regIndex A O (tableBound D) (outReg b)) ε he m

-- Arbitrary positive margin, same compiled hidden network, only untied head scaled.
theorem finite_margin (D : Finset (List A)) (hD : ∀ p ∈ D, 0 < p.length)
    (f : List A → O) (g : A → O) (ε : ℝ) (he : 0 < ε)
    (β : ℝ) (hβ : 0 < β) :
    ∃ M : Model (Option A) O (dim A O (tableBound D)+1),
      M.depth = 4 ∧ (∀ i, M.pos i = fun _ => 0) ∧
      (∀ l : Fin M.depth, (M.blocks l).count = 1) ∧
      (∀ p ∈ D, Margin (listLogits M p) (f p) β) := by
  obtain ⟨m, γ, hγ, hfit⟩ := finite_table_reference D hD f g ε he
  let R := refModel D hD f g ε he m
  have hc : 0 < β / γ := div_pos hβ hγ
  refine ⟨scaleModel R (β/γ), rfl, (fun _ => rfl), ?_, ?_⟩
  · intro l
    exact compile_one_head (refProgram D (table_valid D hD) f g)
      (embedding (O:=O) (tableBound D))
      (fun b => regIndex A O (tableBound D) (outReg b)) ε he m l
  · intro p hp
    have hf : Margin (listLogits R p) (f p) γ := hfit p hp
    have hh := scale_margin R (β/γ) hc p (f p) γ hf
    have hmul : β/γ*γ = β := by field_simp [ne_of_gt hγ]
    rwa [hmul] at hh

-- Pure token-only input without a distinguished BOS cannot fit this table.
-- No finite-resource assumption beyond the actual model definition is added.
theorem no_bos_two_lengths {d : ℕ} (M : Model A O d)
    (hpos : ∀ i, M.pos i = fun _ => 0) (a : A) (b c : O) (hbc : b ≠ c) :
    ¬ (strictWinner (logits M (fun _ => a) 0) b ∧
       strictWinner (logits M (fun _ => a) 1) c) := by
  rintro ⟨h₁,h₂⟩
  have hb := h₁ c (Ne.symm hbc)
  have hc := h₂ b hbc
  have h := model_homogeneous M hpos
  rw [h a 1 b, h a 1 c] at hc
  exact lt_asymm hb hc

-- Preserve the sharp elementary bound used in S4, now for generic output types.
theorem softmax_margin_bound (z : O → ℝ) (a : O) (β : ℝ)
    (h : Margin z a β) :
    1 / (1 + ((Fintype.card O - 1 : ℕ) : ℝ) * Real.exp (-β))
      ≤ Stochastic.softmax z a := by
  let S := (Finset.univ : Finset O).erase a
  let Z := ∑ b, Real.exp (z b)
  let B := 1 + ((Fintype.card O - 1 : ℕ) : ℝ) * Real.exp (-β)
  have hB : 0 < B := by dsimp [B]; positivity
  have hZ : 0 < Z := Stochastic.softmax_den_pos z
  have hcard : S.card = Fintype.card O - 1 := by
    simp [S]
  have hsplit : Z = Real.exp (z a) + ∑ b ∈ S, Real.exp (z b) := by
    have hh := Finset.sum_erase_add (Finset.univ : Finset O)
      (fun b => Real.exp (z b)) (Finset.mem_univ a)
    dsimp [Z, S]
    linarith only [hh]
  have hs : (∑ b ∈ S, Real.exp (z b)) ≤
      ((Fintype.card O - 1 : ℕ) : ℝ) * Real.exp (z a - β) := by
    calc
      _ ≤ ∑ b ∈ S, Real.exp (z a - β) := by
        apply Finset.sum_le_sum
        intro b hb
        apply Real.exp_le_exp.mpr
        have hm := h b (Finset.mem_erase.mp hb).1
        linarith
      _ = _ := by simp [hcard]
  have hsum : Z ≤ Real.exp (z a) * B := by
    rw [hsplit]
    have he : Real.exp (z a - β) = Real.exp (z a) * Real.exp (-β) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [he] at hs
    dsimp [B]
    linarith only [hs]
  change 1/B ≤ Real.exp (z a)/Z
  apply (le_div_iff₀ hZ).2
  calc
    1/B*Z = Z/B := by ring
    _ ≤ Real.exp (z a) := (div_le_iff₀ hB).2 hsum

-- Finite exhaustion: an actual family of strict winners, with probability
-- tending to one pointwise. No claim of a common finite parameter vector.
theorem pointwise_reference (D : ℕ → Finset (List A))
    (hD : ∀ n p, p ∈ D n → 0 < p.length)
    (hmono : ∀ n k, n ≤ k → D n ⊆ D k)
    (f : List A → O) (g : A → O) (ε : ℝ) (he : 0 < ε) :
    ∃ M : (n : ℕ) → Model (Option A) O (dim A O (tableBound (D n))+1),
      ∀ p, (∃ n, p ∈ D n) →
        (∃ k, ∀ n ≥ k, strictWinner (listLogits (M n) p) (f p)) ∧
        (∀ η : ℝ, 0 < η → ∃ k, ∀ n ≥ k,
          1-η < Stochastic.softmax (listLogits (M n) p) (f p)) := by
  have hex : ∀ n : ℕ, ∃ M : Model (Option A) O (dim A O (tableBound (D n))+1),
      ∀ p ∈ D n, Margin (listLogits M p) (f p) ((n:ℝ)+1) := by
    intro n
    obtain ⟨M, _, _, _, hm⟩ := finite_margin (D n) (hD n) f g ε he
      ((n:ℝ)+1) (by positivity)
    exact ⟨M, hm⟩
  choose M hm using hex
  refine ⟨M, ?_⟩
  intro p hp
  obtain ⟨n₀, hn₀⟩ := hp
  constructor
  · refine ⟨n₀, ?_⟩
    intro n hn
    exact margin_strict _ _ _ (by positivity) (hm n p (hmono n₀ n hn hn₀))
  · intro η hη
    obtain ⟨j, hj⟩ := exists_nat_gt ((Fintype.card O : ℝ)/η)
    refine ⟨max n₀ j, ?_⟩
    intro n hn
    have hmem := hmono n₀ n ((le_max_left _ _).trans hn) hn₀
    have hjn : j ≤ n := (le_max_right _ _).trans hn
    have hjnr : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hjn
    have hq : (Fintype.card O : ℝ) < η * Real.exp ((n:ℝ)+1) := by
      have h0 := (div_lt_iff₀ hη).1 (hj.trans_le hjnr)
      have h1 := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp ((n:ℝ)+1)) hη.le
      nlinarith only [h0,h1,hη]
    have hb : (Fintype.card O : ℝ) * Real.exp (-((n:ℝ)+1)) < η := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_iff₀ (Real.exp_pos _)).2 hq
    have hr := Risk.softmax_error_bound _ _ _ (hm n p hmem)
    linarith only [hr,hb]

end
end LTIntRelease.Literature.ModernCausal.S4R
