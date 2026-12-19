/- Shared formal support for the paper results. -/
import Mathlib

namespace LTIntRelease
open scoped BigOperators

abbrev Vec (d : Nat) := Fin d → ℝ
abbrev Mat (d : Nat) := Fin d → Fin d → ℝ
abbrev Seq (T : Type) (n : Nat) := Fin n → T
abbrev Embedding (T : Type) (d : Nat) :=
  (n : Nat) → Seq T n → Seq (Vec d) n
abbrev Predictor (T : Type) := List T → T

structure Task (T : Type) where
  valid : List T → Prop
  reference : List T → List T

def ExactMatch {T : Type} (reference observed : List T) : Prop :=
  observed = reference

def ParsedMatch {T : Type} (reference : List T)
    (observed : Option (List T)) : Prop :=
  observed = some reference

structure PromptInterface (T U : Type) where
  prompt : List T → List U
  extract : List U → Option (List T)

def Observed {T U : Type} (p : PromptInterface T U)
    (run : List U → List U) (input : List T) : Option (List T) :=
  p.extract (run (p.prompt input))

theorem missing_not_correct {T : Type} (ys : List T) :
    ¬ ParsedMatch ys none := by
  simp [ParsedMatch]

theorem finite_inputs (T : Type) [Fintype T] (n : Nat) :
    Finite (Seq T n) := inferInstance

theorem enumeration_ext {T U : Type} {n : Nat}
    (f g : Seq T n → U) (h : ∀ x, f x = g x) : f = g :=
  funext h

inductive DigitToken (b : Nat) where
  | digit : Fin b → DigitToken b
  | separator : DigitToken b
  deriving DecidableEq

def additionInput {b : Nat} (a bs : List (Fin b)) :
    List (DigitToken b) :=
  a.map DigitToken.digit ++ [DigitToken.separator] ++
    bs.map DigitToken.digit ++ [DigitToken.separator]

def additionOutput {b : Nat} (o : List (Fin b)) :
    List (DigitToken b) :=
  o.map DigitToken.digit ++ [DigitToken.separator]

theorem additionInput_length {b : Nat} (a bs : List (Fin b))
    (c : Nat) (ha : a.length = c) (hb : bs.length = c) :
    (additionInput a bs).length = 2*c+2 := by
  simp [additionInput, ha, hb] <;> omega

theorem additionOutput_length {b : Nat} (o : List (Fin b))
    (c : Nat) (ho : o.length = c+1) :
    (additionOutput o).length = c+2 := by
  simp [additionOutput, ho] <;> omega

-- M-048: locality at a concrete input, not a property of LLM weights.
def LocallyDetermined {T U : Type} {n : Nat}
    (k : Nat) (f : Seq T n → U) : Prop :=
  ∀ x, ∃ s : Finset (Fin n), s.card ≤ k ∧
    ∀ y, (∀ i ∈ s, y i = x i) → f y = f x

-- M-049/067/101/141: contracts for external results.
-- No existence claim without an explicit proof.
def Realizes {T P : Type} (task : Task T)
    (run : P → List T → Option (List T)) (p : P) : Prop :=
  ∀ x, task.valid x → run p x = some (task.reference x)

def IdealExists {T P : Type} (task : Task T)
    (run : P → List T → Option (List T)) : Prop :=
  ∃ p, Realizes task run p

def MinimalRealization {T P : Type} (task : Task T)
    (run : P → List T → Option (List T)) (params : P → Nat)
    (p : P) : Prop :=
  Realizes task run p ∧
    ∀ p', Realizes task run p' → params p ≤ params p'

-- cost counts all processed tokens, including hidden ones.
def Complexity {P : Type} (valid : P → Prop) (cost : P → Nat)
    (c : Nat) : Prop :=
  IsLeast {k : Nat | ∃ p, valid p ∧ cost p = k} c

def LinearProxy (c len : Nat → Nat) (scale : ℝ) : Prop :=
  0 < scale ∧ ∀ n, (c n : ℝ) = scale * (len n : ℝ)

structure HiddenTrace (T : Type) where
  input : List T
  intermediate : List T
  output : List T

-- External CoT question: the exact effect depends on the class of computations.
def MoreExpressive {F : Type} (without withCoT : F → Prop) : Prop :=
  (∀ f, without f → withCoT f) ∧ ∃ f, withCoT f ∧ ¬ without f

-- M-047: counterexample to a literal saturation of the entropy of the whole string.
-- Entropy of the uniform law on k^n equiprobable words.
noncomputable def uniformWordEntropy (k n : Nat) : ℝ :=
  Real.log ((k : ℝ)^n)

theorem binary_entropy_linear (n : Nat) :
    uniformWordEntropy 2 n = (n : ℝ) * Real.log 2 := by
  simp [uniformWordEntropy, Real.log_pow]

theorem binary_entropy_step (n : Nat) :
    uniformWordEntropy 2 (n+1) > uniformWordEntropy 2 n := by
  rw [binary_entropy_linear, binary_entropy_linear]
  push_cast
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

-- The general entropy bound is a statement, not an axiom.
noncomputable def entropy {I : Type} [Fintype I] (p : I → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

def EntropyBound : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (p : I → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    entropy p ≤ Real.log (Fintype.card I : ℝ)

-- For an ideal model, the same function determines all admissible inputs.
theorem realizes_unique_output {T P : Type} (task : Task T)
    (run : P → List T → Option (List T)) (p q : P)
    (hp : Realizes task run p) (hq : Realizes task run q)
    (x : List T) (hx : task.valid x) : run p x = run q x := by
  rw [hp x hx, hq x hx]

-- M-090: sufficiency of positional information has explicit semantics.
-- No claim that an arbitrary embedding satisfies the contract.
def PositionRecoverable {T : Type} {d : Nat} (emb : Embedding T d) : Prop :=
  ∃ recover : Vec d → Nat, ∀ n (s : Seq T n) (i : Fin n),
    recover (emb n s i) = i.val

theorem complexity_unique {P : Type} (valid : P → Prop)
    (cost : P → Nat) {a b : Nat}
    (ha : Complexity valid cost a) (hb : Complexity valid cost b) :
    a = b := by
  exact le_antisymm (ha.2 hb.1) (hb.2 ha.1)

-- For entropy, p=0 contributes 0 (Real.log 0 is defined as 0 in Mathlib).
-- The key estimate is via log x ≤ x−1, for x>0.
theorem entropy_le_log_card {I : Type} [Fintype I] [Nonempty I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1) :
    entropy p ≤ Real.log (Fintype.card I : ℝ) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  have hterm : ∀ i : I, -(p i * Real.log (p i)) ≤
      p i * Real.log N + (1/N - p i) := by
    intro i
    by_cases hz : p i = 0
    · simp only [hz, zero_mul, neg_zero, sub_zero, zero_add]
      positivity
    · have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
      have hprod : 0 < N * p i := mul_pos hN hpi
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1) hprod)
      have hm := mul_le_mul_of_nonneg_left hlog (hp i)
      rw [Real.log_div (by norm_num) hprod.ne', Real.log_one,
        Real.log_mul hN.ne' hpi.ne'] at hm
      have hcancel : p i * (1 / (N * p i)) = 1/N := by
        field_simp [hN.ne', hpi.ne'] <;> ring
      calc
        -(p i * Real.log (p i)) =
            p i * (0 - (Real.log N + Real.log (p i))) +
            p i * Real.log N := by ring
        _ ≤ p i * (1 / (N * p i) - 1) + p i * Real.log N :=
            add_le_add_right hm _
        _ = p i * Real.log N + (1/N - p i) := by
            rw [mul_sub, hcancel, mul_one] <;> ring
  unfold entropy
  rw [← Finset.sum_neg_distrib]
  calc
    (∑ i, -(p i * Real.log (p i))) ≤
        ∑ i, (p i * Real.log N + (1/N - p i)) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = Real.log N := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change 1 * Real.log N + (N * (1 / N) - 1) = Real.log N
      field_simp [hN.ne']
      <;> ring

theorem word_cardinality (T : Type) [Fintype T] (n : Nat) :
    Fintype.card (Seq T n) = (Fintype.card T)^n := by
  simp [Seq, Fintype.card_fun]

-- M-047: entropy bound for the whole sequence, not for a single token.
theorem entropy_bound_contract : EntropyBound := by
  intro I _ _ p hp hs
  exact entropy_le_log_card p hp hs

theorem uniform_mass_sum (I : Type) [Fintype I] [Nonempty I] :
    (∑ _ : I, (1 : ℝ) / (Fintype.card I : ℝ)) = 1 := by
  have hN : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card I))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]

theorem uniform_entropy (I : Type) [Fintype I] [Nonempty I] :
    entropy (fun _ : I => (1 : ℝ) / (Fintype.card I : ℝ)) =
      Real.log (Fintype.card I : ℝ) := by
  have hN : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card I))
  have h : (Fintype.card I : ℝ) * (1 / (Fintype.card I : ℝ)) = 1 := by
    field_simp [hN]
  unfold entropy
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.log_div one_ne_zero hN, Real.log_one]
  calc
    -((Fintype.card I : ℝ) * ((1 / (Fintype.card I : ℝ)) *
      (0 - Real.log (Fintype.card I : ℝ)))) =
      ((Fintype.card I : ℝ) * (1 / (Fintype.card I : ℝ))) *
        Real.log (Fintype.card I : ℝ) := by ring
    _ = _ := by rw [h, one_mul]

theorem word_entropy_bound (T : Type) [Fintype T] [Nonempty T]
    (n : Nat) (p : Seq T n → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : (∑ x, p x) = 1) :
    entropy p ≤ (n : ℝ) * Real.log (Fintype.card T : ℝ) := by
  classical
  letI : Nonempty (Seq T n) := ⟨fun _ => Classical.choice inferInstance⟩
  have h := entropy_le_log_card p hp hs
  rw [word_cardinality] at h
  push_cast at h
  rw [Real.log_pow] at h
  exact h

theorem uniform_word_entropy_exact (T : Type) [Fintype T] [Nonempty T]
    (n : Nat) :
    entropy (fun _ : Seq T n => (1 : ℝ) / (Fintype.card (Seq T n) : ℝ)) =
      uniformWordEntropy (Fintype.card T) n := by
  classical
  letI : Nonempty (Seq T n) := ⟨fun _ => Classical.choice inferInstance⟩
  rw [uniform_entropy, word_cardinality]
  simp [uniformWordEntropy]

-- M-050, M-141: minima exist over nonempty classes with natural costs.
-- Neither theorem proves that a transformer realization exists.
theorem complexity_exists {P : Type} (valid : P → Prop)
    (cost : P → Nat) (h : ∃ p, valid p) :
    ∃ c, Complexity valid cost c := by
  classical
  have hn : ∃ n : Nat, ∃ p, valid p ∧ cost p = n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨cost p, p, hp, rfl⟩
  refine ⟨Nat.find hn, ?_⟩
  exact ⟨Nat.find_spec hn, fun n hn' => Nat.find_min' hn hn'⟩

theorem minimal_realization_exists {T P : Type} (task : Task T)
    (run : P → List T → Option (List T)) (params : P → Nat)
    (h : IdealExists task run) :
    ∃ p, MinimalRealization task run params p := by
  classical
  obtain ⟨c, hc⟩ := complexity_exists (Realizes task run) params h
  obtain ⟨p, hp, he⟩ := hc.1
  refine ⟨p, hp, ?_⟩
  intro q hq
  rw [he]
  exact hc.2 (show params q ∈ {k : Nat | ∃ p, Realizes task run p ∧
    params p = k} from ⟨q, hq, rfl⟩)

-- Count the lengths of the input, hidden and output tokens explicitly.
def HiddenTrace.tokenCount {T : Type} (tr : HiddenTrace T) : Nat :=
  tr.input.length + tr.intermediate.length + tr.output.length

theorem hidden_count_ge_output {T : Type} (tr : HiddenTrace T) :
    tr.output.length ≤ tr.tokenCount := by
  unfold HiddenTrace.tokenCount
  omega

end LTIntRelease
