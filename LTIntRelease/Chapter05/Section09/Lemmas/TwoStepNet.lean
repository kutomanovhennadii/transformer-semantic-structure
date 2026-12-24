/- Helper lemmas of Theorem 550, items 2 and 3, and of Theorem 552: the transformer on the language of two steps,
its boundary with the ports, the contrasts after the two removals, and one step that acquires the code. -/
import LTIntRelease.Chapter05.Section09.Lemmas.Acquire
import LTIntRelease.Chapter05.Section09.Lemmas.Step

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset P01R P04 LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### Continuity of the probabilities -/

section Cont
variable {F O : Type*} [TopologicalSpace F] [Fintype O] [Nonempty O] {l : F → O → ℝ}

theorem logp_continuous (hl : ∀ o, Continuous fun y => l y o) (o : O) :
    Continuous fun y => Real.log (softmax (l y) o) := by
  simp only [natcanc_log_softmax]
  exact (hl o).sub ((continuous_finset_sum _ fun b _ => (hl b).rexp).log fun y => (natcanc_Z_pos (l y)).ne')

theorem softmax_continuous (hl : ∀ o, Continuous fun y => l y o) (o : O) : Continuous fun y => softmax (l y) o :=
  (hl o).rexp.div (continuous_finset_sum _ fun b _ => (hl b).rexp) fun y => (natcanc_Z_pos (l y)).ne'

end Cont

namespace TwoStep

instance : Nonempty Word := ⟨.zero⟩

/-! ### The transformer on the language -/

/-- The input of the transformer: the prefix with the beginning symbol `none`. -/
def tok (x : List Word) : List (Option Word) := none :: x.map some

theorem tok_adm (x : List Word) : Admissible none (tok x) := ⟨x.map some, rfl, by simp⟩

theorem weight_nonneg (ω : Idx) : 0 ≤ weight ω := by
  obtain ⟨⟨u, v⟩, z⟩ := ω
  rcases z with _ | ⟨w, t⟩
  · cases u <;> cases v <;> norm_num [weight, pr]
  · cases u <;> cases v <;> cases w <;> cases t <;> norm_num [weight, pr]

theorem weight_sum : ∑ ω, weight ω = 1 := by
  rw [sum_idx]
  have h : ∀ s : Bool × Bool, weight (s, none) + (weight (s, some (true, true)) + weight (s, some (true, false)) +
      (weight (s, some (false, true)) + weight (s, some (false, false)))) = 1 / 4 := fun s => by
    simp only [weight, if_true, Bool.false_eq_true, if_false]
    ring
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num

section Net
variable {ε : ℝ} (hε : 0 < ε) (d : ℕ) {n : ℕ} (w : Fin n → ℕ)

/-- The prediction setting of the transformer with all its parameters on the language of two steps. -/
def net : PredictionSetting Idx Word (ParSpace (Option Word) Word d n w) where
  μ := weight
  μ_nonneg := weight_nonneg
  μ_sum := weight_sum
  Y := text
  eos := .eos
  N := 8
  text_end ω := ⟨(text ω).dropLast, by revert ω; decide +kernel, by revert ω; decide +kernel⟩
  text_length := by decide +kernel
  Θ := Set.univ
  Θ_open := isOpen_univ
  q θ x := softmax ((transformer ε (asTheta θ)).response (tok x))
  q_pos _ _ _ := natcanc_softmax_pos _
  q_sum _ _ _ := natcanc_sum_softmax _
  q_smooth x a := (nll_contDiff (fun b => response_contDiff hε coord_contDiff (tok x) b) a).contDiffOn

theorem net_isLanguage : IsLanguage (net hε d w) := ⟨rfl, rfl, rfl⟩

/-- The rows of the natural loss: a text and a position. -/
abbrev Row := Σ ω : Idx, Fin (text ω).length

theorem net_loss : IsNaturalLoss ε (net hε d w).R (fun i : Row => weight i.1)
    (fun i => tok ((text i.1).take i.2)) (fun i => (text i.1).get i.2) := by
  refine ⟨fun i => weight_nonneg _, 0, fun θ => ?_⟩
  rw [zero_add, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  show weight ω * ∑ i : Fin (text ω).length, _ = _
  rw [Finset.mul_sum]
  rfl

end Net

/-! ### The table of prefixes -/

/-- The first and the second prefixes as a rectangular table. -/
def table : RectPrefixes (Option Word) Bool Bool Bool where
  bos := none
  x₁ s := tok (x₁ s)
  t w := [some .along, some (lastWord w)]
  m := 4
  m_pos := by norm_num
  len _ := rfl
  role j := by
    match j with
    | 0 => exact Or.inl fun _ _ _ => rfl
    | 1 => exact Or.inl fun _ _ _ => rfl
    | 2 => exact Or.inr fun _ _ _ => rfl
    | 3 => exact Or.inl fun _ _ _ => rfl
    | n + 4 => exact Or.inl fun _ _ _ => rfl
  t_ne _ := List.cons_ne_nil _ _
  inj := by
    intro a b
    revert a b
    decide +kernel
  adm p := tok_adm (x₂ p)

theorem χ_left (u : Bool) : ∑ v, χ (u, v) = 0 := by
  rw [Fintype.sum_bool]
  cases u <;> norm_num [χ, sgn]

theorem χ_right (v : Bool) : ∑ u, χ (u, v) = 0 := by
  rw [Fintype.sum_bool]
  cases v <;> norm_num [χ, sgn]

theorem χ_sq (s : Bool × Bool) : χ s ^ 2 = 1 := by
  obtain ⟨u, v⟩ := s
  cases u <;> cases v <;> norm_num [χ, sgn]

theorem τ_sq (s : (Bool × Bool) × Bool) : τ s ^ 2 = 1 := by
  obtain ⟨⟨u, v⟩, w⟩ := s
  cases u <;> cases v <;> cases w <;> norm_num [τ, χ, sgn]

theorem χ_ne (s : Bool × Bool) : χ s ≠ 0 := fun h => by
  have := χ_sq s
  rw [h] at this
  norm_num at this

theorem card_four : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num

theorem χ_unit : ∑ s, χ s ^ 2 = Fintype.card (Bool × Bool) := by
  simp only [χ_sq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-! ### The contrasts after the removals and the boundary -/

/-- The logarithm of the ratio of the probabilities of "and" and the end, divided by `log 3`. -/
def ratio (l : Word → ℝ) : ℝ := (Real.log (softmax l .and) - Real.log (softmax l .eos)) / Real.log 3

section Boundary
variable {ε : ℝ} {d : ℕ} {w : Fin 3 → ℕ} (θ : ParSpace (Option Word) Word d 3 w)

/-- The complete state of the boundary: all coordinates of the messages that the first prefix sends to the later
positions in the three blocks. -/
def ports (ε : ℝ) (s : Bool × Bool) (i : Fin 3 × Fin 4 × Fin (d + 1)) : ℝ :=
  (transformer ε (asTheta θ)).sent (tok (x₁ s)) i.1 i.2.1 i.2.2

/-- The messages with the given coordinates. -/
def messages (y : Fin 3 × Fin 4 × Fin (d + 1) → ℝ) (k j : ℕ) : Fin (d + 1) → ℝ :=
  if h : k < 3 ∧ j < 4 then fun i => y (⟨k, h.1⟩, ⟨j, h.2⟩, i) else 0

/-- The second prediction read from the complete state of the boundary in the context `b`. -/
def reader (ε : ℝ) (b : Bool) (y : Fin 3 × Fin 4 × Fin (d + 1) → ℝ) : ℝ :=
  ratio ((transformer ε (asTheta θ)).responseCut 4 (messages y) (tok (x₂ ((true, true), b))))

/-- `β`: the contrast after the removal of the component `χ` from the messages of the first prefix. -/
def betaCut (ε : ℝ) : ℝ := (∑ s, τ s * ratio ((transformer ε (asTheta θ)).responseOff table χ s)) / 8

/-- `β_e`: the contrast after the removal at the very place where the first result is written. -/
def betaEarly (ε : ℝ) : ℝ := (∑ s, τ s * ratio ((transformer ε (asTheta θ)).responseEarly table χ 1 s)) / 8

/-- `E[χ h(x₁)]`: the coefficient of the coordinate `i` of the marked message: the one that the last position of the
first prefix sends in the last block. -/
def markCoef (ε : ℝ) (i : Fin (d + 1)) : ℝ :=
  (∑ s, χ s * (transformer ε (asTheta θ)).sent (tok (x₁ s)) 2 3 i) / 4

theorem reader_eq (I : ℕ → ℕ → Fin (d + 1) → ℝ) (y : Fin 3 × Fin 4 × Fin (d + 1) → ℝ)
    (h : ∀ i, y i = I i.1 i.2.1 i.2.2) (s : Bool × Bool) (b : Bool) :
    reader θ ε b y = ratio ((transformer ε (asTheta θ)).responseCut 4 I (tok (x₂ (s, b)))) := by
  unfold reader CausalNet.responseCut
  have h1 : ∀ k < 3, ∀ j < 4, messages y k j = I k j := fun k hk j hj => by
    funext i
    rw [messages, dif_pos ⟨hk, hj⟩]
    exact h (⟨k, hk⟩, ⟨j, hj⟩, i)
  have h2 := (transformer ε (asTheta θ)).stateCut_congr (m := 4) h1 (x := tok (x₁ (true, true)))
    (x' := tok (x₁ s)) rfl rfl 3 le_rfl [some .along, some (lastWord b)] (List.cons_ne_nil _ _)
  exact congrArg (fun z => ratio ((transformer ε (asTheta θ)).readout z)) h2

/-- The second prediction depends on the first prefix only through the complete state of the boundary. -/
theorem reads_through (hε : 0 < ε) : ReadsThrough (net hε d w) θ (ports θ ε) (reader θ ε) := by
  intro s
  refine Eq.trans ?_ (reader_eq (ε := ε) θ ((transformer ε (asTheta θ)).sent (tok (x₁ s.1)))
    (ports θ ε s.1) (fun i => rfl) s.1 s.2).symm
  have h := (transformer ε (asTheta θ)).stateCut_sent (m := 4) (tok (x₁ s.1)) 3 (tok (x₂ s)) (Or.inr rfl)
  exact (congrArg (fun z => ratio ((transformer ε (asTheta θ)).readout z)) h).symm

theorem reader_removed (s : Bool × Bool) (b : Bool) :
    reader θ ε b (removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s) =
      ratio ((transformer ε (asTheta θ)).responseOff table χ (s, b)) :=
  reader_eq θ (fun k j => removed (uniformWeight (Bool × Bool)) χ
    (fun x => (transformer ε (asTheta θ)).sent (tok (x₁ x)) k j) s) _
    (fun i => by
      show removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s i = removed (uniformWeight (Bool × Bool)) χ
        (fun x => (transformer ε (asTheta θ)).sent (tok (x₁ x)) i.1 i.2.1) s i.2.2
      rw [removed_coord, removed_coord]
      rfl) s b

/-- `β = E[χ g(W⁻)]`. -/
theorem betaCut_eq : betaCut θ ε = contrastOf (uniformWeight (Bool × Bool)) χ (halfDiff (reader θ ε))
    (removed (uniformWeight (Bool × Bool)) χ (ports θ ε)) := by
  unfold betaCut contrastOf
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool, ← reader_removed, ← reader_removed]
  obtain ⟨a, ha⟩ : ∃ a, a = reader θ ε true (removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = reader θ ε false (removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s) := ⟨_, rfl⟩
  show _ = (Fintype.card (Bool × Bool) : ℝ)⁻¹ * χ s * ((reader θ ε true _ - reader θ ε false _) / 2)
  rw [← ha, ← hb, card_four]
  show (χ s * sgn true * a + χ s * sgn false * b) / 8 = _
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

/-! ### Continuity of the quantities of the theorems -/

theorem resp_continuous (hε : 0 < ε) (p : List (Option Word)) (o : Word) :
    Continuous fun θ : ParSpace (Option Word) Word d 3 w => (transformer ε (asTheta θ)).response p o :=
  (response_contDiff (n := 0) hε coord_contDiff p o).continuous

theorem ratio_continuous {F : Type*} [TopologicalSpace F] {l : F → Word → ℝ}
    (hl : ∀ o, Continuous fun y => l y o) : Continuous fun y => ratio (l y) :=
  ((logp_continuous hl _).sub (logp_continuous hl _)).div_const _

theorem alpha₁_continuous (hε : 0 < ε) : Continuous fun θ => α₁ (net hε d w) θ :=
  (continuous_finset_sum _ fun s _ => continuous_const.mul
    (((logp_continuous (resp_continuous hε (tok (x₁ s))) .along).sub
      (logp_continuous (resp_continuous hε (tok (x₁ s))) .back)).div_const _)).div_const _

theorem alpha₂_continuous (hε : 0 < ε) : Continuous fun θ => α₂ (net hε d w) θ :=
  (continuous_finset_sum _ fun s _ => continuous_const.mul
    (((logp_continuous (resp_continuous hε (tok (x₂ s))) .and).sub
      (logp_continuous (resp_continuous hε (tok (x₂ s))) .eos)).div_const _)).div_const _

theorem betaCut_continuous (hε : 0 < ε) :
    Continuous fun θ : ParSpace (Option Word) Word d 3 w => betaCut θ ε :=
  (continuous_finset_sum _ fun s _ => continuous_const.mul (ratio_continuous fun o =>
    (responseOff_contDiff (n := 0) table χ hε coord_contDiff s o).continuous)).div_const _

theorem betaEarly_continuous (hε : 0 < ε) :
    Continuous fun θ : ParSpace (Option Word) Word d 3 w => betaEarly θ ε :=
  (continuous_finset_sum _ fun s _ => continuous_const.mul (ratio_continuous fun o =>
    (responseEarly_contDiff (n := 0) table χ hε coord_contDiff 1 s o).continuous)).div_const _

theorem markCoef_continuous (hε : 0 < ε) (i : Fin (d + 1)) :
    Continuous fun θ : ParSpace (Option Word) Word d 3 w => markCoef θ ε i :=
  (continuous_finset_sum _ fun s _ => continuous_const.mul ((continuous_apply i).comp
    (sent_contDiff (n := 0) hε coord_contDiff (tok (x₁ s)) 2 3).continuous)).div_const _

end Boundary

/-! ### The laws of the acquired rows -/

/-- The twelve probes. -/
abbrev Probe := (Bool × Bool) ⊕ ((Bool × Bool) × Bool)

/-- The prefix of a probe. -/
def probe : Probe → List Word := Sum.elim x₁ x₂

/-- The two words that continue the probe: with the positive and with the negative sign. -/
def wordPos : Probe → Word := Sum.elim (fun _ => .along) fun _ => .and
def wordNeg : Probe → Word := Sum.elim (fun _ => .back) fun _ => .eos

/-- The sign of the probe. -/
def signOf : Probe → Bool := Sum.elim (fun s => s.1 == s.2) fun s => (s.1.1 == s.1.2) == s.2

/-- The preferred word of the probe. -/
def preferred (a : Probe) : Word := if signOf a then wordPos a else wordNeg a

theorem word_ne (a : Probe) : wordPos a ≠ wordNeg a := by revert a; decide

/-- The law of a probe with a small positive probability of the other words. -/
def rowLaw (a : Probe) (c : Word) : ℝ :=
  (if c = wordPos a then pr (signOf a) * (9999 / 10000) - 1 / 90000 else 0) +
    (if c = wordNeg a then (1 - pr (signOf a)) * (9999 / 10000) - 1 / 90000 else 0) + 1 / 90000

theorem rowLaw_pos (a : Probe) : rowLaw a (wordPos a) = pr (signOf a) * (9999 / 10000) := by
  rw [rowLaw, if_pos rfl, if_neg (word_ne a)]
  ring

theorem rowLaw_neg (a : Probe) : rowLaw a (wordNeg a) = (1 - pr (signOf a)) * (9999 / 10000) := by
  rw [rowLaw, if_neg (word_ne a).symm, if_pos rfl]
  ring

theorem pr_bounds (b : Bool) : 1 / 4 ≤ pr b ∧ pr b ≤ 3 / 4 := by cases b <;> norm_num [pr]

theorem rowLaw_lower (a : Probe) : 1 / 11 < rowLaw a (wordPos a) ∧ 1 / 11 < rowLaw a (wordNeg a) := by
  have h := pr_bounds (signOf a)
  rw [rowLaw_pos, rowLaw_neg]
  constructor <;> nlinarith [h.1, h.2]

theorem rowLaw_gt (a : Probe) (c : Word) : 0 < rowLaw a c := by
  by_cases h1 : c = wordPos a
  · rw [h1]
    exact lt_trans (by norm_num) (rowLaw_lower a).1
  · by_cases h2 : c = wordNeg a
    · rw [h2]
      exact lt_trans (by norm_num) (rowLaw_lower a).2
    · rw [rowLaw, if_neg h1, if_neg h2]
      norm_num

theorem card_word : (Fintype.card Word : ℝ) = 11 := by
  have h : Fintype.card Word = 11 := by decide
  rw [h]
  norm_num

theorem rowLaw_sum (a : Probe) : ∑ c, rowLaw a c = 1 := by
  unfold rowLaw
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
    Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_word]
  ring

theorem rowLaw_preferred (a : Probe) : 1 / 2 < rowLaw a (preferred a) := by
  unfold preferred
  cases h : signOf a
  · rw [if_neg Bool.false_ne_true, rowLaw_neg, h]
    norm_num [pr]
  · rw [if_pos rfl, rowLaw_pos, h]
    norm_num [pr]

theorem rowLaw_ratio (a : Probe) :
    (Real.log (rowLaw a (wordPos a)) - Real.log (rowLaw a (wordNeg a))) / Real.log 3 = sgn (signOf a) := by
  have hk := log_three_pos
  have h4 : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h5 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  rw [rowLaw_pos, rowLaw_neg]
  cases signOf a
  · rw [show pr false = 1 / 4 from rfl, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), h4, h5,
      show sgn false = -1 from rfl, div_eq_iff hk.ne']
    ring
  · rw [show pr true = 3 / 4 from rfl, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), h4, h5,
      show sgn true = 1 from rfl, div_eq_iff hk.ne']
    ring

/-- The excess loss of the acquired row. -/
theorem rowLaw_kl (a : Probe) (p : Word → ℝ) (h1 : p (wordPos a) = pr (signOf a))
    (h2 : p (wordNeg a) = 1 - pr (signOf a)) (h0 : ∀ c, c ≠ wordPos a ∧ c ≠ wordNeg a → p c = 0) :
    finiteKL p (rowLaw a) < 0.0010 := by
  have hb := pr_bounds (signOf a)
  have hp : ∑ c, p c = 1 := by
    rw [Fintype.sum_eq_add _ _ (word_ne a) h0, h1, h2]
    ring
  have hr : -Real.log (9999 / 10000) < 0.0010 := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt ?_
    norm_num
  rw [finiteKL_eq_log p _ (rowLaw_gt a) (by rw [hp, rowLaw_sum]),
    Fintype.sum_eq_add _ _ (word_ne a) (fun c hc => by rw [h0 c hc, zero_mul]), h1, h2, rowLaw_pos, rowLaw_neg,
    Real.log_mul (by linarith) (by norm_num), Real.log_mul (by linarith) (by norm_num)]
  refine lt_of_eq_of_lt ?_ hr
  ring

/-- The conditional law of the language at the probe. -/
theorem law_probe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : PredictionSetting Idx Word E} (hL : IsLanguage L) (a : Probe) :
    L.p (probe a) (wordPos a) = pr (signOf a) ∧ L.p (probe a) (wordNeg a) = 1 - pr (signOf a) ∧
      ∀ c, c ≠ wordPos a ∧ c ≠ wordNeg a → L.p (probe a) c = 0 := by
  have hp : ∀ x c, L.p x c = cylP weight text (x ++ [c]) / cylP weight text x := fun x c => by
    rw [← hL.P_eq, ← hL.P_eq]
    rfl
  simp only [hp]
  rcases a with s | s
  · have e1 : probe (Sum.inl s) = x₁ s := rfl
    have e2 : wordPos (Sum.inl s) = .along := rfl
    have e3 : wordNeg (Sum.inl s) = .back := rfl
    have e4 : signOf (Sum.inl s) = (s.1 == s.2) := rfl
    rw [e1, e2, e3, e4]
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · rw [P_along, P_x₁]
      ring
    · rw [P_back, P_x₁]
      ring
    · rw [P_zero _ (prefix_other₁ s c hc), zero_div]
  · have h := pr_pos (s.1.1 == s.1.2)
    have e1 : probe (Sum.inr s) = x₂ s := rfl
    have e2 : wordPos (Sum.inr s) = .and := rfl
    have e3 : wordNeg (Sum.inr s) = .eos := rfl
    have e4 : signOf (Sum.inr s) = ((s.1.1 == s.1.2) == s.2) := rfl
    rw [e1, e2, e3, e4]
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · rw [P_and, P_x₂]
      exact mul_div_cancel_left₀ _ (by positivity)
    · rw [P_eos, P_x₂]
      exact mul_div_cancel_left₀ _ (by positivity)
    · rw [P_zero _ (prefix_other₂ s c hc), zero_div]

/-! ### The table of logits -/

theorem tok_probe_injective : Function.Injective fun a => tok (probe a) := fun a b h =>
  probes_injective a b (List.map_injective_iff.2 (Option.some_injective _) (List.cons.inj h).2)

/-- The logits: the logarithms of the acquired laws at the probes and zero at the other prefixes. -/
def logits : List (Option Word) → Word → ℝ :=
  Function.extend (fun a => tok (probe a)) (fun a c => Real.log (rowLaw a c)) 0

theorem logits_probe (a : Probe) : logits (tok (probe a)) = fun c => Real.log (rowLaw a c) :=
  tok_probe_injective.extend_apply _ _ a

theorem logits_other {p : List (Option Word)} (h : ¬∃ a, tok (probe a) = p) : logits p = 0 :=
  Function.extend_apply' _ _ _ h

theorem softmax_probe (a : Probe) : softmax (logits (tok (probe a))) = rowLaw a := by
  rw [logits_probe]
  exact softmax_log (rowLaw_gt a) (rowLaw_sum a)

theorem loss_zero (o : Word) : -Real.log (softmax (0 : Word → ℝ) o) = Real.log (Fintype.card Word) := by
  rw [natcanc_log_softmax]
  simp only [Pi.zero_apply, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, zero_sub,
    neg_neg]

theorem row_next : ∀ (ω : Idx) (i : Fin (text ω).length) (a : Probe), probe a = (text ω).take i →
    (text ω).get i = wordPos a ∨ (text ω).get i = wordNeg a := by decide +kernel

theorem loss_probe (i : Row) (a : Probe) (h : tok (probe a) = tok ((text i.1).take i.2)) :
    -Real.log (softmax (logits (tok ((text i.1).take i.2))) ((text i.1).get i.2)) < Real.log (Fintype.card Word) := by
  have h1 : probe a = (text i.1).take i.2 :=
    List.map_injective_iff.2 (Option.some_injective _) (List.cons.inj h).2
  rw [← h, softmax_probe, card_word, neg_lt, ← Real.log_inv]
  refine Real.log_lt_log (by norm_num) ?_
  rcases row_next i.1 i.2 a h1 with h2 | h2 <;> rw [h2, ← one_div]
  · exact (rowLaw_lower a).1
  · exact (rowLaw_lower a).2

theorem loss_row (i : Row) : -Real.log (softmax (logits (tok ((text i.1).take i.2))) ((text i.1).get i.2)) ≤
    Real.log (Fintype.card Word) := by
  by_cases h : ∃ a, tok (probe a) = tok ((text i.1).take i.2)
  · obtain ⟨a, ha⟩ := h
    exact (loss_probe i a ha).le
  · rw [logits_other h]
    exact (loss_zero _).le

/-! ### One step that acquires the code -/

/-- The prefixes visited by the language. -/
def visited : Finset (List (Option Word)) :=
  (Finset.univ.image fun i : Row => tok ((text i.1).take i.2)) ∪ Finset.univ.image fun a : Probe => tok (probe a)

/-- The loss on a row does not exceed the loss of the uniform law if the logits are the exact ones or zero. -/
theorem loss_of_table (j : Row) {l : Word → ℝ}
    (h : l = logits (tok ((text j.1).take j.2)) ∨ l = 0) :
    -Real.log (softmax l ((text j.1).get j.2)) ≤ Real.log (Fintype.card Word) := by
  rcases h with h | h
  · rw [h]
    exact loss_row j
  · rw [h]
    exact (loss_zero _).le

set_option maxHeartbeats 1000000 in
/-- The start and the point after the step: internal weights `θ₀`, `θ₁` that differ by the write of the code, the
output matrix `U` of the point after the step, and the direction of descent between them. The matrix `U'` gives
the same natural predictions at `θ₁` by the bypass alone. -/
theorem exists_acquired {ε : ℝ} (hε : 0 < ε) : ∃ (d : ℕ) (w : Fin 3 → ℕ)
    (θ₀ θ₁ : Theta (Option Word) Word d 3 w) (U U' : Word → Fin (d + 1) → ℝ) (a : ℝ) (i : Fin (d + 1)), 0 < a ∧
    0 < ⟪gradient (net hε d w).R (toPar (withOutput θ₀ 0)),
      toPar (withOutput θ₀ 0) - toPar (withOutput θ₁ U)⟫_ℝ ∧
    (∀ s, (transformer ε (withOutput θ₁ U)).sent (tok (x₁ s)) 2 3 i = a * χ s) ∧
    (∀ s, (transformer ε (withOutput θ₀ 0)).sent (tok (x₁ s)) 2 3 i = 0) ∧
    (∀ p ∈ visited, (transformer ε (withOutput θ₁ U)).response p = logits p) ∧
    (∀ s, (transformer ε (withOutput θ₁ U)).responseOff table χ s = 0) ∧
    (∀ s, (transformer ε (withOutput θ₁ U)).responseEarly table χ 1 s = 0) ∧
    (∀ p ∈ visited, (transformer ε (withOutput θ₁ U')).response p = logits p) ∧
    ∀ s, (transformer ε (withOutput θ₁ U')).responseOff table χ s = logits (tok (x₂ s)) := by
  classical
  have hmem : ∀ i : Row, tok ((text i.1).take i.2) ∈ visited := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨d, w, θ₀, θ₁, hA⟩ := exists_acquire (O := Word) table χ χ_left χ_right χ_unit visited (by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact tok_adm _
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
      exact tok_adm _)
    (fun s => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a : Probe => tok (probe a))
      (Finset.mem_univ (Sum.inr s)))) hε
  obtain ⟨S, hS⟩ : ∃ S : List (Option Word) → Word → ℝ, S = fun p => if p.length ≤ 4 then logits p else 0 :=
    ⟨_, rfl⟩
  obtain ⟨a, i, ha, hcode⟩ := hA.code
  obtain ⟨U, hU, hoff, hearly, hU0⟩ := hA.table logits S
  obtain ⟨U', hU', hoff', -, -⟩ := hA.table logits logits
  have hS1 : ∀ p, S p = logits p ∨ S p = 0 := fun p => by
    rw [hS]
    by_cases h : p.length ≤ 4
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  have hS2 : ∀ s : (Bool × Bool) × Bool, S (table.x₂ s) = 0 := fun s => by
    rw [hS]
    exact if_neg (by show ¬(6 ≤ 4); norm_num)
  have hloss : ∀ j : Row, -Real.log (softmax ((transformer ε (withOutput θ₀ U)).response
      (tok ((text j.1).take j.2))) ((text j.1).get j.2)) ≤ Real.log (Fintype.card Word) := by
    intro j
    refine loss_of_table j ?_
    rcases hU0 _ (hmem j) with h | h
    · exact Or.inl h
    · rcases hS1 (tok ((text j.1).take j.2)) with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr (h.trans h2)
  refine ⟨d, w, θ₀, θ₁, U, U', a, i, ha, ?_, fun s => (hcode U s).1, fun s => (hcode 0 s).2, hU, fun s => ?_,
    fun s => ?_, hU', fun s => ?_⟩
  · refine descent_direction hε (net_loss hε d w) θ₀ θ₁ U ?_
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hloss j) (weight_nonneg _)) ?_
    obtain ⟨j, hj⟩ : ∃ j : Row, j = ⟨((true, true), some (true, true)), ⟨3, by decide⟩⟩ := ⟨_, rfl⟩
    have hjp : tok (probe (Sum.inl (true, true))) = tok ((text j.1).take j.2) := by rw [hj]; rfl
    have hjw : 0 < weight j.1 := by
      rw [hj]
      norm_num [weight, pr]
    refine ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ hjw⟩
    have hR : (transformer ε (withOutput θ₀ U)).response (tok ((text j.1).take j.2)) =
        logits (tok ((text j.1).take j.2)) := by
      rcases hU0 _ (hmem j) with h | h
      · exact h
      · rw [h, hS]
        refine if_pos ?_
        rw [← hjp]
        exact le_rfl
    rw [hR]
    exact loss_probe j _ hjp
  · rw [hoff s, if_neg (χ_ne _), hS2]
  · rw [hearly s, if_neg (χ_ne _), hS2]
  · rw [hoff' s, if_neg (χ_ne _)]
    rfl

/-! ### The quantities at the point after the step -/

section Values
variable {ε : ℝ} (hε : 0 < ε) {d : ℕ} {w : Fin 3 → ℕ} {θ : ParSpace (Option Word) Word d 3 w}
  (h : ∀ p ∈ visited, (transformer ε (asTheta θ)).response p = logits p)
include h

theorem q_probe (a : Probe) : (net hε d w).q θ (probe a) = rowLaw a := by
  show softmax ((transformer ε (asTheta θ)).response (tok (probe a))) = _
  rw [h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a : Probe => tok (probe a))
    (Finset.mem_univ a))), softmax_probe]

theorem Y₁_value (s : Bool × Bool) : Y₁ (net hε d w) θ s = χ s := by
  have h1 : (net hε d w).q θ (x₁ s) = rowLaw (Sum.inl s) := q_probe hε h (Sum.inl s)
  unfold Y₁
  rw [h1, χ_eq]
  exact rowLaw_ratio (Sum.inl s)

theorem Y₂_value (s : (Bool × Bool) × Bool) : Y₂ (net hε d w) θ s = τ s := by
  have h1 : (net hε d w).q θ (x₂ s) = rowLaw (Sum.inr s) := q_probe hε h (Sum.inr s)
  unfold Y₂
  rw [h1, τ_eq]
  exact rowLaw_ratio (Sum.inr s)

theorem α₁_value : α₁ (net hε d w) θ = 1 := by
  unfold α₁
  simp only [Y₁_value hε h, ← pow_two, χ_sq]
  norm_num

theorem α₂_value : α₂ (net hε d w) θ = 1 := by
  unfold α₂
  simp only [Y₂_value hε h, ← pow_two, τ_sq]
  norm_num

theorem Δ_value : Δ₁ (net hε d w) θ < 0.0010 ∧ Δ₂ (net hε d w) θ < 0.0010 := by
  have hk : ∀ a : Probe, finiteKL ((net hε d w).p (probe a)) ((net hε d w).q θ (probe a)) < 0.0010 := fun a => by
    obtain ⟨h1, h2, h3⟩ := law_probe (net_isLanguage hε d w) a
    rw [q_probe hε h a]
    exact rowLaw_kl a _ h1 h2 h3
  constructor
  · unfold Δ₁
    rw [div_lt_iff₀ (by norm_num)]
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hk (Sum.inl s)).trans_le ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_four, mul_comm]
  · unfold Δ₂
    rw [div_lt_iff₀ (by norm_num)]
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hk (Sum.inr s)).trans_le ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    norm_num

end Values

theorem ratio_zero : ratio 0 = 0 := by
  unfold ratio
  rw [natcanc_log_softmax, natcanc_log_softmax]
  simp

/-- The sensitivity of the boundary equals one when the removal leaves no contrast and the marked message is `a χ`. -/
theorem cut_value {ε : ℝ} (hε : 0 < ε) {d : ℕ} {w : Fin 3 → ℕ} {θ : ParSpace (Option Word) Word d 3 w}
    (h : ∀ p ∈ visited, (transformer ε (asTheta θ)).response p = logits p)
    (h0 : ∀ s, (transformer ε (asTheta θ)).responseOff table χ s = 0) {a : ℝ} (ha : 0 < a) {i : Fin (d + 1)}
    (hc : ∀ s, (transformer ε (asTheta θ)).sent (tok (x₁ s)) 2 3 i = a * χ s) :
    ∃ c R : Fin 3 × Fin 4 × Fin (d + 1) → ℝ, IsCut (Hi := fun _ => ℝ) (uniformWeight (Bool × Bool)) χ
      (halfDiff (reader θ ε)) (ports θ ε) c R ∧ ∑ j, c j * R j = 1 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 × Fin 4 × Fin (d + 1), p = (2, 3, i) := ⟨_, rfl⟩
  have hport : ∀ s, ports θ ε s p = a * χ s := fun s => by
    rw [hp]
    exact hc s
  have hg : ∀ s, halfDiff (reader θ ε) (ports θ ε s) = χ s := fun s => by
    have h1 := fun b => (reads_through θ hε (s, b)).symm.trans (Y₂_value hε h (s, b))
    show (reader θ ε true (ports θ ε s) - reader θ ε false (ports θ ε s)) / 2 = χ s
    rw [show reader θ ε true (ports θ ε s) = τ (s, true) from h1 true,
      show reader θ ε false (ports θ ε s) = τ (s, false) from h1 false]
    show (χ s * sgn true - χ s * sgn false) / 2 = χ s
    simp only [sgn, if_true, Bool.false_eq_true, if_false]
    ring
  have hg0 : ∀ s, halfDiff (reader θ ε) (removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s) = 0 := fun s => by
    show (reader θ ε true _ - reader θ ε false _) / 2 = 0
    rw [reader_removed, reader_removed, h0, h0, sub_self, zero_div]
  have hterm : ∀ v : Fin 3 × Fin 4 × Fin (d + 1) → ℝ, ∑ j, (if j = p then a⁻¹ else 0) * ‖v j‖ = a⁻¹ * ‖v p‖ := by
    intro v
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  refine ⟨fun j => if j = p then a⁻¹ else 0, fun j => if j = p then a else
    Real.sqrt (varOf (uniformWeight (Bool × Bool)) fun s => ports θ ε s j), ?_, ?_⟩
  · exact
      { c_nonneg := fun j => by
          show 0 ≤ if j = p then a⁻¹ else 0
          split_ifs
          · exact (inv_pos.2 ha).le
          · exact le_rfl
        R_nonneg := fun j => by
          show 0 ≤ if j = p then a else _
          split_ifs
          · exact ha.le
          · exact Real.sqrt_nonneg _
        deviation := fun j => by
          show _ ≤ (if j = p then a else _) ^ 2
          by_cases hj : j = p
          · rw [if_pos hj, hj, varOf_eq]
            refine (sub_le_self _ (sq_nonneg _)).trans (le_of_eq ?_)
            have h1 : ∀ s, ‖ports θ ε s p‖ ^ 2 = a ^ 2 := fun s => by
              rw [hport, Real.norm_eq_abs, sq_abs, mul_pow, χ_sq, mul_one]
            simp only [h1]
            rw [← Finset.sum_mul, (uniformWeight (Bool × Bool)).sum_one, one_mul]
          · rw [if_neg hj, Real.sq_sqrt (varOf_nonneg _)]
        natural := fun s s' => by
          rw [hg, hg, hterm fun j => ports θ ε s j - ports θ ε s' j]
          show _ ≤ a⁻¹ * ‖ports θ ε s p - ports θ ε s' p‖
          rw [hport, hport, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha,
            inv_mul_cancel_left₀ ha.ne']
        changed := fun s s' => by
          rw [hg0, hg0, sub_self, abs_zero, hterm fun j =>
            removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s j -
              removed (uniformWeight (Bool × Bool)) χ (ports θ ε) s' j]
          exact mul_nonneg (inv_pos.2 ha).le (norm_nonneg _) }
  · simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), if_pos rfl, inv_mul_cancel₀ ha.ne']

end TwoStep

end
end LTIntRelease.LTInt.Ch5
