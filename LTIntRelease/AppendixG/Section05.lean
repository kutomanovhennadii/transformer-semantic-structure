/- Section G.5 (Two Finite Examples and Their Scope): Definition 838, Lemma 839, Theorem 840, Corollary 841,
Propositions 842–845. Definition 838 is described in the file of lemmas. -/
import LTIntRelease.AppendixG.Section05.Lemmas

namespace LTIntRelease.LTInt.AppG
open Finset P05 P01R Filter Topology
noncomputable section

/-! ### Lemma 839. What must be transmitted across the memory boundary -/

open LTIntRelease.Literature.ModernCausal.DenseHeads LTIntRelease.Literature.ModernCausal.DenseDecoder in
/-- Lemma 839 (What must be transmitted across the memory boundary).
1. For a nonempty old part `o` it suffices to transmit the logarithm of the mass `ℓ` and the normalized mean `v` of the
   values: with the data `ℓ'`, `v'` of the new part `s` the response of the attention equals
   `σ(ℓ - ℓ') v + (1 - σ(ℓ - ℓ')) v'`. If one of the parts is empty, the response is the mean of the other one.
2. Having these data at every access across the boundary `p`, one recovers all states of the new positions
   `p, …, p + k - 1` after `K` layers from the initial states of these positions alone. -/
theorem transmitted_across_the_boundary :
    (∀ {P F : Type*} [DecidableEq P] [NormedAddCommGroup F] [NormedSpace ℝ F] (o s : Finset P) (score : P → ℝ)
      (value : P → F), Disjoint o s →
      (o.Nonempty → s.Nonempty → prefixPortValue (o ∪ s) score value =
        (1 / (1 + Real.exp (-(prefixPortLogMass o score - prefixPortLogMass s score)))) • prefixPortValue o score value +
        (1 - 1 / (1 + Real.exp (-(prefixPortLogMass o score - prefixPortLogMass s score)))) •
          prefixPortValue s score value) ∧
      (o = ∅ → prefixPortValue (o ∪ s) score value = prefixPortValue s score value) ∧
      (s = ∅ → prefixPortValue (o ∪ s) score value = prefixPortValue o score value)) ∧
    ∀ {d : ℕ} (layers : ℕ → Block d) (p k K : ℕ), 0 < p → ∀ x : State d,
      denseSuffixReconstruction layers p k (denseSuffixExtract p k x) K (denseActualTranscript layers p k K x) =
        denseSuffixExtract p k (denseNaturalStack layers x K) := by
  constructor
  · intro P F _ _ _ o s score value hd
    refine ⟨fun ho hs => ?_, fun h => by rw [h, empty_union], fun h => by rw [h, union_empty]⟩
    rw [actual_prefix_port_split o s score value hd ho hs]
    have h1 : ∀ l r : ℝ, prefixMixWeight l r = 1 / (1 + Real.exp (-(l - r))) := by
      intro l r
      unfold prefixMixWeight
      rw [neg_sub, Real.exp_sub]
      have := Real.exp_pos l
      have := Real.exp_pos r
      field_simp
    unfold prefixMix
    rw [h1]
  · intro d layers p k K hp x
    exact dense_actual_stack_suffix_exact layers p k K hp x

/-! ### Theorem 840. Price of separate responses -/

section Ports
variable {n J : ℕ} {Y : Fin J → Type*} [∀ j, NormedAddCommGroup (Y j)]

/-- Theorem 840 (Price of separate responses). `S j B x` is the response of the port `j` in the world `B` to the pair of
roles `x`, `P` its covering code with the price `P.cost j` bits for one argument and the stability `γ`, `0 < γ < ln 3`,
`m = n²`. `indexMarginPrice γ = ℓ(γ) - ℓ(ln 3)` with `ℓ(z) = ln(1 + exp z) - 3 z / 4`.
1. If in each world each of the `J` ports depends on only one role or is constant and
   `C = J log₂ 3 + n ∑ j, c j < m`, then `h₂⁻¹(1 - C/m)` on `[0, 1/2]` is defined uniquely and the excess risk of the
   last response is at least `d_γ h₂⁻¹(1 - C/m)`.
2. For a fixed choice of roles, when the port `j` has the actual arguments `I j`, the same holds with
   `C = ∑ j, |I j| c j`. -/
theorem price_of_separate_responses (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ ∧ γ < Real.log 3)
    (H : (Fin n × Fin n) → (∀ j, Y j) → IndexFullToken n → ℝ) (P : PortCode H γ)
    (S : ∀ j, IndexBits n → Fin n × Fin n → Y j) (hS : ∀ j B x, ‖S j B x‖ ≤ P.R j) :
    ((∀ B j, OneRole (S j B)) →
      (J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j < ((n * n : ℕ) : ℝ) →
      (∃! r, r ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropyBits r =
        1 - ((J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j) / ((n * n : ℕ) : ℝ)) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), entropyBits r =
        1 - ((J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j) / ((n * n : ℕ) : ℝ) →
        indexMarginPrice γ * r ≤ indexFinalRisk n hn (indexPortLogits H S)) ∧
    ∀ (I : Fin J → Type) [∀ j, Fintype (I j)] (sample : ∀ j, I j → Fin n × Fin n) (idx : ∀ j, Fin n × Fin n → I j),
      (∀ j B x, S j B x = S j B (sample j (idx j x))) →
      ∑ j, (Fintype.card (I j) : ℝ) * P.cost j < ((n * n : ℕ) : ℝ) →
      (∃! r, r ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropyBits r =
        1 - (∑ j, (Fintype.card (I j) : ℝ) * P.cost j) / ((n * n : ℕ) : ℝ)) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), entropyBits r =
        1 - (∑ j, (Fintype.card (I j) : ℝ) * P.cost j) / ((n * n : ℕ) : ℝ) →
        indexMarginPrice γ * r ≤ indexFinalRisk n hn (indexPortLogits H S) := by
  have hm : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hn
  have hd := indexMarginPrice_pos γ hγ.2
  have hΔ := index_final_risk_nonnegative n hn (indexPortLogits H S)
  have hc : ∀ j, 0 ≤ P.cost j := fun j => cost_nonneg (P.cap_pos j) (P.cap_le j)
  constructor
  · intro hsep hC
    have hC0 : 0 ≤ (J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (Real.log_nonneg (by norm_num)) log_two_pos.le))
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => hc j))
    refine price_threshold hm hC0 hC.le hd hΔ fun hE => ?_
    have h1 := (index_T95_actual_port_risk hn ⟨0, hn⟩ H S P.R P.eps γ hγ.2 P.cap P.quant P.cost P.cap_pos P.cap_le hS
      P.cover P.stable hE).1 fun B j => (oneRole_iff ⟨0, hn⟩ S j B).1 (hsep B j)
    rw [portBudget_eq] at h1
    exact h1
  · intro I _ sample idx hfactor hC
    have hC0 : 0 ≤ ∑ j, (Fintype.card (I j) : ℝ) * P.cost j :=
      sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hc j)
    refine price_threshold hm hC0 hC.le hd hΔ fun hE => ?_
    exact actual_T95_fixed_roles S P.cap P.quant sample idx hfactor (indexTableMass n) (index_table_mass_nonnegative n)
      (index_table_mass_total n) (n * n) (Nat.mul_pos hn hn) (indexEnumeratedBit n hn) (indexAddressAt n hn)
      (index_table_pre_uniform n hn) P.cap_pos P.cost P.cap_le P.eps
      (fun B x => indexLogitContrast (H x fun j => S j B x)) γ _ hE
      (fun j B B' x h => P.cover j _ _ (hS j B x) (hS j B' x) h)
      (fun B B' x h => P.stable x _ _ (fun j => hS j B x) (fun j => hS j B' x) h)
      (index_final_risk_margin n hn (indexPortLogits H S) γ hγ.2)

/-! ### Corollary 841. Joint distinction -/

/-- Corollary 841 (Joint distinction). In the conditions of Theorem 840 let `C < m`, let `r = h₂⁻¹(1 - C/m)`, and let the
excess risk with the ports `S` be strictly smaller than `d_γ r`.
1. There are a world and a port whose response is not determined by either of the roles separately; if the whole
   dependence of this response on the pair passes through the query `q`, the query is not determined by one role either.
2. Any ports `S'` with separate responses in all worlds and the same bounds on the code and on stability have a strictly
   larger excess risk. -/
theorem joint_distinction (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ ∧ γ < Real.log 3)
    (H : (Fin n × Fin n) → (∀ j, Y j) → IndexFullToken n → ℝ) (P : PortCode H γ)
    (S : ∀ j, IndexBits n → Fin n × Fin n → Y j) (hS : ∀ j B x, ‖S j B x‖ ≤ P.R j)
    (hC : (J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j < ((n * n : ℕ) : ℝ)) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hr' : entropyBits r = 1 - ((J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j) / ((n * n : ℕ) : ℝ))
    (hrisk : indexFinalRisk n hn (indexPortLogits H S) < indexMarginPrice γ * r) :
    (∃ B j, ¬OneRole (S j B) ∧
      ∀ (Q : Type) (q : Fin n × Fin n → Q) (response : Q → Y j), (∀ x, S j B x = response (q x)) → ¬OneRole q) ∧
    ∀ S' : ∀ j, IndexBits n → Fin n × Fin n → Y j, (∀ j B x, ‖S' j B x‖ ≤ P.R j) → (∀ B j, OneRole (S' j B)) →
      indexFinalRisk n hn (indexPortLogits H S) < indexFinalRisk n hn (indexPortLogits H S') := by
  constructor
  · have h1 : ∃ B j, ¬OneRole (S j B) := by
      refine Classical.byContradiction fun h => ?_
      push_neg at h
      exact absurd (((price_of_separate_responses hn hγ H P S hS).1 h hC).2 r hr hr') (not_le.2 hrisk)
    obtain ⟨B, j, h⟩ := h1
    refine ⟨B, j, h, fun Q q response hq hone => h ?_⟩
    have h2 : S j B = fun x => response (q x) := funext hq
    rw [h2]
    exact hone.comp response
  · intro S' hS' hsep
    exact hrisk.trans_le (((price_of_separate_responses hn hγ H P S' hS').1 hsep hC).2 r hr hr')

end Ports

/-! ### Proposition 842. How many queries must be distinguished -/

/-- Proposition 842 (How many queries must be distinguished). `B i`, `i < m`, are independent equiprobable bits of the
world `w`. The port `j` sends the query `q j t x`, which depends on the history `t` of the previous responses and on the
argument `x`, and receives the response `read j w (q j t x)`. For an attained history the queries are united if they
give one response in all compatible worlds; `adaptiveQueryCount` is the number of classes `N_j(t)`. A response to one
query is encoded, in the worlds compatible with the history, by `cap j` values, `log₂ (cap j) ≤ c j`. If the bits are
recovered from all responses with the mean error `e`, then `∑ j, c j E N_j ≥ m (1 - h₂(e))`. -/
theorem queries_to_distinguish {Ω X R : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    {Q : Type*} (μ : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hμ1 : ∑ w, μ w = 1) {m : ℕ} (hm : 0 < m) (J : ℕ) (B : ℕ → Ω → Bool)
    (hB : ∀ b : Fin m → Bool, prb μ (pre B m) b = 1 / (2 : ℝ) ^ m) (S : ℕ → Ω → X → R)
    (q : ∀ j, (Fin j → X → R) → X → Q) (read : ℕ → Ω → Q → R) (hS : ∀ j w x, S j w x = read j w (q j (pre S j w) x))
    (cap : ℕ → ℕ) (hcap : ∀ j, 0 < cap j) (c : ℕ → ℝ) (hc : ∀ j, Real.log (cap j : ℝ) ≤ c j * Real.log 2)
    (code : ∀ j, (Fin j → X → R) → Q → Ω → Fin (cap j))
    (hcode : ∀ j t u w w', pre S j w = t → pre S j w' = t → code j t u w = code j t u w' → read j w u = read j w' u)
    (guess : ℕ → (Fin J → X → R) → Bool) :
    (m : ℝ) * (1 - entropyBits
        ((∑ i ∈ range m, prb μ (fun w => decide (B i w ≠ guess i (pre S J w))) true) / (m : ℝ))) ≤
      ∑ j ∈ range J, c j * ∑ t, prb μ (pre S j) t * (adaptiveQueryCount (pre S j) (q j) (read j) t : ℝ) := by
  have key : ∀ (g : ℕ → (Fin J → X → R) → Bool) (E : ℝ), E ≤ 1 / 2 →
      (∑ i ∈ range m, prb μ (fun w => decide (B i w ≠ g i (pre S J w))) true) / (m : ℝ) ≤ E →
      (m : ℝ) * (1 - binaryEntropyNats E / Real.log 2) ≤
        ∑ j ∈ range J, c j * ∑ t, prb μ (pre S j) t * (adaptiveQueryCount (pre S j) (q j) (read j) t : ℝ) :=
    fun g E hE herr => actual_F1 μ hμ hμ1 m J hm B hB S q read hS cap hcap c hc
      (fun j t k w => code j t (q j t k.out) w) (fun j t k w w' h h' h'' => hcode j t _ w w' h h' h'') g E hE herr
  obtain ⟨e, he⟩ : ∃ e, e = (∑ i ∈ range m, prb μ (fun w => decide (B i w ≠ guess i (pre S J w))) true) / (m : ℝ) :=
    ⟨_, rfl⟩
  rw [← he]
  by_cases h : e ≤ 1 / 2
  · exact key guess e h he.ge
  · have h1 : (∑ i ∈ range m, prb μ (fun w => decide (B i w ≠ !guess i (pre S J w))) true) / (m : ℝ) = 1 - e := by
      have h2 : ∀ i, prb μ (fun w => decide (B i w ≠ !guess i (pre S J w))) true =
          1 - prb μ (fun w => decide (B i w ≠ guess i (pre S J w))) true := by
        intro i
        rw [← prb_not μ hμ1]
        congr 1
        funext w
        cases B i w <;> cases guess i (pre S J w) <;> rfl
      have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
      rw [sum_congr rfl fun i _ => h2 i, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div,
        div_self hm', ← he]
    have h3 := key (fun i t => !guess i t) (1 - e) (by linarith [not_le.1 h]) h1.le
    rw [binaryEntropy_symm] at h3
    exact h3

/-! ### Proposition 843. Merging of addresses -/

/-- Proposition 843 (Merging of addresses). `Ω` is the set of the worlds compatible with a fixed attained history, `μ`
the conditional law on it. The `k` addresses are merged at the step `j`: they receive one common response `common w`,
encoded by `cap₀` values, `log₂ cap₀ ≤ c₀`. At each of the later `J` ports the address `x` sends a query that depends on
the common response and on the responses of the previous ports, and the response to one query is encoded by `cap l`
values, `log₂ (cap l) ≤ c l`. Then the conditional entropy in bits of the bits of these addresses is at most
`c₀ + k ∑ l, c l + ∑ s, h₂(e_s)`, where `e_s` is the error of recovery of the bit `s` from all responses. -/
theorem merging_of_addresses {Ω A R : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    (μ : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hμ1 : ∑ w, μ w = 1) (k J : ℕ) (B : ℕ → Ω → Bool) (current : Ω → Fin k → A)
    (common : Ω → A) (hcommon : ∀ w x, current w x = common w) {cap₀ : ℕ} (hcap₀ : 0 < cap₀) (code₀ : Ω → Fin cap₀)
    (hcode₀ : ∀ w w', code₀ w = code₀ w' → common w = common w') {c₀ : ℝ}
    (hc₀ : Real.log (cap₀ : ℝ) ≤ c₀ * Real.log 2) (S : ℕ → Ω → Fin k → R) (Q : ℕ → Type*)
    (q : ∀ l, Fin k → A → (Fin l → Fin k → R) → Q l) (read : ∀ l, Ω → Q l → R)
    (hS : ∀ l < J, ∀ w x, S l w x = read l w (q l x (current w x) (pre S l w))) (cap : ℕ → ℕ)
    (hcap : ∀ l < J, 0 < cap l) (code : ∀ l, A × (Fin l → Fin k → R) → Q l → Ω → Fin (cap l))
    (hcode : ∀ l < J, ∀ t u w w', common w = t.1 → pre S l w = t.2 → common w' = t.1 → pre S l w' = t.2 →
      code l t u w = code l t u w' → read l w u = read l w' u) (c : ℕ → ℝ)
    (hc : ∀ l < J, Real.log (cap l : ℝ) ≤ c l * Real.log 2) (guess : ℕ → A × (Fin J → Fin k → R) → Bool) :
    ent μ (pre B k) / Real.log 2 ≤ c₀ + (k : ℝ) * (∑ l ∈ range J, c l) +
      ∑ i ∈ range k, entropyBits (prb μ (fun w => decide (B i w ≠ guess i (common w, pre S J w))) true) := by
  have h := actual_F3 μ hμ hμ1 k J B current common hcommon cap₀ hcap₀ code₀ hcode₀ c₀ hc₀ S Q q read
    (fun l hl w x => by rw [hS l hl w x, hcommon]) cap hcap (fun l t x w => code l t (q l x t.1 t.2) w)
    (fun l hl t x w w' h1 h2 h3 h4 h5 => hcode l hl t _ w w' h1 h2 h3 h4 h5) c hc guess
  rw [div_le_iff₀ log_two_pos, add_mul, Finset.sum_mul]
  refine h.trans_eq (congrArg _ (sum_congr rfl fun i _ => ?_))
  unfold entropyBits
  rw [div_mul_cancel₀ _ log_two_pos.ne']

/-! ### Proposition 844. Two attention blocks -/

/-- Proposition 844 (Two attention blocks). `indexWitnessModel n hn η` is a decoder with two attention blocks, fixed
absolute positional features, the positive addition `1` in the normalization, a free head and a local block with
multiplication.
1. For every error `η > 0` and every `n` its full negative log-probability on the language of the table exceeds the
   minimal one by less than `η`.
2. For fixed `η`, `γ` there is a constant `K` such that for all `n ≥ 2` the ports `indexWitnessS`, through which the
   model computes its last logits, have covering codes with the stability `γ` and the budget for the comparison of
   separate responses `J log₂ 3 + n ∑ j, c j` is at most `K n log² n`. -/
theorem two_attention_blocks {η : ℝ} (hη : 0 < η) :
    (∀ (n : ℕ) (hn : 0 < n), (indexWitnessModel n hn η).depth = 2 ∧ twoBlockNLL n hn η - indexBayesNLL n < η) ∧
    ∀ γ : ℝ, 0 < γ → ∃ K : ℝ, ∀ (n : ℕ) (hn : 0 < n), 2 ≤ n → ∃ P : PortCode (indexWitnessH n hn η) γ,
      (∀ j B x, ‖indexWitnessS n hn η j B x‖ ≤ P.R j) ∧
      indexPortLogits (indexWitnessH n hn η) (indexWitnessS n hn η) = indexWitnessFinalLogits n hn η ∧
      (IndexWitnessJ η n : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, P.cost j ≤ K * (n * Real.log n ^ 2) := by
  refine ⟨fun n hn => ⟨rfl, twoBlockNLL_excess n hn hη⟩, fun γ hγ => ?_⟩
  obtain ⟨A, B, hA, hB, h⟩ := index_witness_resource_envelope η γ hη hγ
  refine ⟨A / (2 * Real.log 2 ^ 2) + B, fun n hn h2 => ?_⟩
  obtain ⟨cap, quant, h3, h4, h5⟩ := index_witness_quantizers n h2 η γ hη hγ
  refine ⟨⟨indexWitnessPortRadius η n, fun _ => indexUniformPortEps γ (indexCertifiedLip η n), cap, quant,
    indexWitnessPortCost η γ n, h3, h4, h5, fun x a b ha hb hab =>
      index_witness_port_stable n hn h2 η γ hη hγ x a b ha hb hab⟩,
    fun j C x => index_witness_port_radius n hn η hη h2 C x j, index_witness_port_logits_eq n hn η, ?_⟩
  have h6 := h n h2
  rw [portBudget_eq] at h6
  refine h6.trans ?_
  have h7 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have h8 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos h7
  have h9 : 2 * Real.log 2 ^ 2 ≤ n * Real.log n ^ 2 :=
    mul_le_mul h7 (pow_le_pow_left₀ log_two_pos.le h8 2) (sq_nonneg _) (by linarith)
  have h10 : 0 < 2 * Real.log 2 ^ 2 := by
    have := log_two_pos
    positivity
  have h11 : A ≤ A / (2 * Real.log 2 ^ 2) * (n * Real.log n ^ 2) := by
    calc A = A / (2 * Real.log 2 ^ 2) * (2 * Real.log 2 ^ 2) := (div_mul_cancel₀ A h10.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (div_nonneg hA h10.le)
  calc A + B * (n : ℝ) * Real.log n ^ 2
      ≤ A / (2 * Real.log 2 ^ 2) * (n * Real.log n ^ 2) + B * (n : ℝ) * Real.log n ^ 2 := by linarith
    _ = _ := by ring

/-! ### Proposition 845. Training in a finite class of trees -/

open MeasureTheory ProbabilityTheory Function in
open LTIntRelease.Literature.ModernCausal.DenseDecoder in
/-- Proposition 845 (Training in a finite class of trees). `trees c`, `c ∈ C`, are finitely many binary trees with `N`
leaves; `treeFamilyMass … c ρ` is the law of the text of the leaves when the root symbol is equiprobable, on each edge
the symbol `s` generates `t` with probability `(1 + ρ s t) / 2`, and a leaf chooses one of `m` synonyms uniformly. The
matrices of distances between the leaves are distinct, and the leaves `i₀`, `j₀` are at distance two in all trees;
`0 < ρ* ≤ R < 1`. There are, chosen before the observation, for each sample size `n` models of one common profile for
all trees and all points `ρ_k = R k / (n + 1)`, `0 ≤ k ≤ n + 1`, of the grid (item 1) such that, under the selection of
the candidate with the minimal empirical loss of these actual models on independent texts, almost surely the topology
stabilizes at the true one, the parameter converges to `ρ*`, and the excess risk of the selected actual model tends to
zero (item 2). -/
theorem training_in_a_finite_class_of_trees {C : Type*} [Fintype C] [Nonempty C] (N : ℕ) (trees : C → LearnedTree)
    (counts : ∀ c, learnedLeafCount (trees c) = N) {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R ∧ R < 1)
    (hinj : ∀ c c', (∀ i j : Fin N,
      learnedPathDistance (learnedLeafAddress (trees c) (Fin.cast (counts c).symm i))
        (learnedLeafAddress (trees c) (Fin.cast (counts c).symm j)) =
      learnedPathDistance (learnedLeafAddress (trees c') (Fin.cast (counts c').symm i))
        (learnedLeafAddress (trees c') (Fin.cast (counts c').symm j))) → c = c') (i₀ j₀ : Fin N)
    (hsib : ∀ c, learnedPathDistance (learnedLeafAddress (trees c) (Fin.cast (counts c).symm i₀))
      (learnedLeafAddress (trees c) (Fin.cast (counts c).symm j₀)) = 2) :
    ∃ fs : TreeGridPrograms trees R hR,
      (∀ n, ∃ (b W L : ℕ) (M : C × Fin (n + 2) →
          Model (Option (LearnedToken m)) (LearnedToken m) (TreePrefixDim N (b + 1))),
        (∀ k, TreeModelProfile N b m W L (M k)) ∧
        ∀ k x, treeModelTextNLL hm (M k) x = treeActualGridLoss N trees counts m hm R hR fs n k x) ∧
      ∀ (c₀ : C) (ρ₀ : ℝ), 0 < ρ₀ → ρ₀ ≤ R →
        ∀ {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace (TreeCommonText N m)]
          [MeasurableSingletonClass (TreeCommonText N m)] (P : Measure Ω) [IsProbabilityMeasure P]
          (sample : ℕ → Ω → TreeCommonText N m), (∀ i, Measurable (sample i)) →
          Pairwise ((IndepFun · · P) on sample) → (∀ i, IdentDistrib (sample i) (sample 0) P P) →
          (∀ x, P.real {ω | sample 0 ω = x} = treeFamilyMass N trees counts m c₀ ρ₀ x) →
          ∀ᵐ ω ∂P,
            (∀ᶠ n in atTop, treeSelectedTopology N trees counts m hm R hR fs (treeEmpiricalFrequency sample ω) n = c₀) ∧
            Tendsto (treeSelectedParameter N trees counts m hm R hR fs (treeEmpiricalFrequency sample ω)) atTop
              (𝓝 ρ₀) ∧
            Tendsto (fun n => ∑ x, treeFamilyMass N trees counts m c₀ ρ₀ x *
                treeActualGridLoss N trees counts m hm R hR fs n
                  (treeSelectedCandidate N trees counts m hm R hR fs (treeEmpiricalFrequency sample ω) n) x -
              ∑ x, treeFamilyMass N trees counts m c₀ ρ₀ x *
                treeExactNLL (treeFamilyMass N trees counts m c₀ ρ₀) x) atTop (𝓝 0) := by
  obtain ⟨fs, -, happrox⟩ := tree_joint_grid_family_exists N trees counts m hm R hR
  refine ⟨fs, fun n => tree_common_grid_models N trees counts m hm R hR fs n, ?_⟩
  intro c₀ ρ₀ hρ0 hρR Ω _ _ _ P _ sample hmeas hind hid hP
  have h := tree_token_only_ae_selection N trees counts m hm R hR fs happrox c₀ ρ₀ ⟨hρ0.le, hρR⟩ hρ0 i₀ j₀
    (fun c i j => learnedPathDistance (learnedLeafAddress (trees c) (Fin.cast (counts c).symm i))
      (learnedLeafAddress (trees c) (Fin.cast (counts c).symm j))) (fun _ _ _ => rfl) hsib hinj P sample hmeas hind hid
    hP
  have hp0 : ∀ x, 0 ≤ treeFamilyMass N trees counts m c₀ ρ₀ x := fun x => by rw [← hP x]; exact measureReal_nonneg
  have hp1 : ∑ x, treeFamilyMass N trees counts m c₀ ρ₀ x = 1 :=
    learned_common_mass_total N (trees c₀) (counts c₀) m hm ρ₀
  filter_upwards [h] with ω hω
  refine ⟨hω.1, hω.2.1, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ∀ n, C × Fin (n + 2), k = fun n =>
      treeSelectedCandidate N trees counts m hm R hR fs (treeEmpiricalFrequency sample ω) n := ⟨_, rfl⟩
  have h1 : Tendsto (fun n => treeTextKL (treeFamilyMass N trees counts m c₀ ρ₀)
      (treeFamilyMass N trees counts m (k n).1 (treeGridPoint R n (k n).2))) atTop (𝓝 0) := by
    rw [hk]
    exact hω.2.2
  have h2 : Tendsto (fun n => ∑ x, treeFamilyMass N trees counts m c₀ ρ₀ x *
      (treeActualGridLoss N trees counts m hm R hR fs n (k n) x -
        treeIdealGridLoss N trees counts m R n (k n) x)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h4 := tendsto_one_div_add_atTop_nhds_zero_nat
      refine h4.congr fun n => ?_
      rw [Nat.cast_add, Nat.cast_one]
    refine squeeze_zero_norm (fun n => ?_) h3
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x, treeFamilyMass N trees counts m c₀ ρ₀ x * (1 / ((n + 1 : ℕ) : ℝ)) := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hp0 x)]
          exact mul_le_mul_of_nonneg_left (happrox n (k n) x) (hp0 x)
      _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]
  have h5 := h1.add h2
  rw [add_zero] at h5
  refine h5.congr fun n => ?_
  have h6 : treeSelectedCandidate N trees counts m hm R hR fs (treeEmpiricalFrequency sample ω) n = k n := by rw [hk]
  rw [h6]
  exact (excess_split _ _ _).symm

end
end LTIntRelease.LTInt.AppG
