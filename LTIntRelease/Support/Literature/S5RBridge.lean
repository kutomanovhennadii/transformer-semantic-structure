/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernFiniteIdeal
import LTIntRelease.Support.Literature.ModernS61SharpWitness

namespace LTIntRelease.Literature.ModernCausal.S5R
open scoped BigOperators
open Classical Hardy DenseHeads DenseDecoder LocalMaps AnchorSimulation
  ReferenceBlocks ProgramSimulation FiniteIdeal Stochastic
noncomputable section

-- Position-sensitive specialization of the accepted S6 certificate.
def positionFactor (L j i : ℕ) : ℝ :=
  (1 + Real.log (N i / N j))^(L-1) / N i

theorem positionFactor_pos (L j i : ℕ) (hi : j < i) :
    0 < positionFactor L j i := by
  have hN : N j ≤ N i := by
    unfold N
    exact add_le_add_right (by exact_mod_cast hi.le) 1
  have hlog : 0 ≤ Real.log (N i / N j) :=
    Real.log_nonneg ((le_div_iff₀ (N_pos j)).2 (by simpa using hN))
  unfold positionFactor
  exact div_pos (pow_pos (by linarith : 0 < 1 + Real.log (N i / N j)) _) (N_pos i)

theorem actual_positional {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s t : ℕ → A) (j i : ℕ)
    (he : Edit s t j) (hi : j < i) (a : O) :
    |logits M s i a - logits M t i a| ≤
      sensitivityBudget (certificate M) * positionFactor M.depth j i :=
  certificate_positional (certificate M) s t j i he hi a

-- Both opposite margins imply a necessary resource/weight proxy.
-- No division by a potentially zero sensitivity budget.
theorem paired_margin_budget {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s t : ℕ → A) (j i : ℕ)
    (he : Edit s t j) (hi : j < i) (a b : O) (hab : a ≠ b)
    (γ : ℝ) (hs : Margin (logits M s i) a γ)
    (ht : Margin (logits M t i) b γ) :
    γ / positionFactor M.depth j i ≤ sensitivityBudget (certificate M) := by
  apply (div_le_iff₀ (positionFactor_pos M.depth j i hi)).2
  have ha := abs_le.mp (actual_positional M s t j i he hi a)
  have hb := abs_le.mp (actual_positional M s t j i he hi b)
  have h1 := hs b (Ne.symm hab)
  have h2 := ht a hab
  nlinarith only [ha.1,ha.2,hb.1,hb.2,h1,h2]

theorem paired_probability_budget {A O : Type*} [Fintype A] [Fintype O]
    [Nonempty O] {d : ℕ} (M : Model A O d) (s t : ℕ → A) (j i : ℕ)
    (he : Edit s t j) (hi : j < i) (a b : O) (hab : a ≠ b)
    (ρ : ℝ) (hρ : 1/2 < ρ)
    (hs : ρ ≤ softmax (logits M s i) a)
    (ht : ρ ≤ softmax (logits M t i) b) :
    (2 - 1/ρ) / positionFactor M.depth j i ≤
      sensitivityBudget (certificate M) := by
  have hp : 0 < ρ := by linarith
  apply paired_margin_budget M s t j i he hi a b hab (2-1/ρ)
  · intro c hc
    exact Risk.probability_gap _ _ _ hc ρ hp hs
  · intro c hc
    exact Risk.probability_gap _ _ _ hc ρ hp ht

-- Parameter-vs-input change: an exact algebraic identity, not a noise law.
theorem input_parameter_split {P O : Type*} (Z Z' : P → O → ℝ)
    (p q : P) (a : O) :
    Z' q a - Z p a = (Z' q a - Z' p a) + (Z' p a - Z p a) := by ring

theorem margin_after_logit_change {O : Type} (z w : O → ℝ) (a : O)
    (γ ε : ℝ) (h : Margin z a γ) (he : ∀ b, |w b - z b| ≤ ε) :
    Margin w a (γ - 2*ε) := by
  intro b hb
  have h1 := abs_le.mp (he a)
  have h2 := abs_le.mp (he b)
  linarith [h b hb,h1.1,h1.2,h2.1,h2.2]

theorem winner_after_logit_change {O : Type} (z w : O → ℝ) (a : O)
    (γ ε : ℝ) (h : Margin z a γ) (he : ∀ b, |w b - z b| ≤ ε)
    (hgap : 2*ε < γ) : strictWinner w a :=
  margin_strict _ _ _ (by linarith) (margin_after_logit_change z w a γ ε h he)

-- One fixed actual modern decoder, not an existential arbitrary logit map.
-- Token: none=BOS, some none=filler, some (some b)=signed bit.
abbrev Token := Option (Option Bool)
def signal (b : Bool) : ℝ := if b then 1 else -1
def signedEmbed (a : Token) : V 1 :=
  fun _ => match a with
  | some (some b) => signal b
  | _ => 0

def signedStream (b : Bool) (i : ℕ) : Token :=
  if i = 0 then none else if i = 1 then some (some b) else some none

def signedRaw : Model Token Bool 2 :=
  compileModel (S61.SharpWitness.program 1) signedEmbed (fun _ => 0) 1 zero_lt_one 0

def signedModel : Model Token Bool 2 :=
  {signedRaw with readout := fun b => if b then signedRaw.readout true else constant 0}

theorem signed_edit : Edit (signedStream true) (signedStream false) 1 := by
  intro i hi
  simp [signedStream,hi]

theorem signed_embedding (b : Bool) :
    (fun i => signedEmbed (signedStream b i)) =
      fun i (_ : Fin 1) => signal b * spike 1 i := by
  funext i a
  by_cases h0 : i = 0
  · subst i
    simp [signedEmbed,signedStream,spike]
  · by_cases h1 : i = 1
    · simp [signedEmbed,signedStream,spike,h0,h1]
    · simp [signedEmbed,signedStream,spike,h0,h1]

def scalarStep (b : Bool) (i : ℕ) : ℝ :=
  S61.SharpWitness.step (fun t => signal b * spike 1 t) i

theorem signed_scalar (b : Bool) (i : ℕ) (hi : 1 < i) :
    scalarStep b i = (S61.SharpWitness.gain (signal b) * signal b) / N i := by
  have hw : (fun t => S61.SharpWitness.gain (signal b * spike 1 t) *
        (signal b * spike 1 t)) =
      fun t => (S61.SharpWitness.gain (signal b) * signal b) * spike 1 t := by
    funext t
    by_cases h : t = 1 <;> simp [spike,h]
  unfold scalarStep S61.SharpWitness.step
  rw [hw,mean_scale_local,mean_spike,if_pos hi.le]
  simp [spike,show i ≠ 1 by omega] <;> ring

theorem signed_state (b : Bool) :
    actualStates (S61.SharpWitness.program 1) 1 0
      (fun i => signedEmbed (signedStream b i)) 1 =
        fun i (_ : Fin 1) => scalarStep b i := by
  have hq : BOSCode.q 0 = 1 := by norm_num [BOSCode.q,N]
  have hN : N 0 = 1 := by norm_num [N]
  change actualStep (.mean S61.SharpWitness.spec) 1 (BOSCode.q 0) (N 0)
    (fun i => signedEmbed (signedStream b i)) = _
  rw [hq,hN,signed_embedding,S61.SharpWitness.actual_step_scalar] <;> rfl

theorem signed_true (b : Bool) (i : ℕ) :
    logits signedModel (signedStream b) i true =
      scalarStep b i / den 1 1 (fun _ : Fin 1 => scalarStep b i) := by
  have he : logits signedModel (signedStream b) i true =
      logits signedRaw (signedStream b) i true := by rfl
  rw [he]
  unfold signedRaw
  rw [compile_logits,show (S61.SharpWitness.program 1).depth = 1 from rfl,signed_state] <;>
    norm_num [BOSCode.q,N]

theorem signed_false (b : Bool) (i : ℕ) :
    logits signedModel (signedStream b) i false = 0 := rfl

theorem signed_strict (b : Bool) (i : ℕ) (hi : 1 < i) :
    strictWinner (logits signedModel (signedStream b) i) b := by
  have hd := den_pos 1 1 zero_lt_one (fun _ : Fin 1 => scalarStep b i)
  have hg := S61.SharpWitness.gain_pos (signal b)
  have hN := N_pos i
  cases b
  · have hneg : scalarStep false i < 0 := by
      rw [signed_scalar false i hi]
      apply div_neg_of_neg_of_pos _ hN
      simpa [signal] using (neg_neg_of_pos hg)
    intro a ha
    cases a
    · exact False.elim (ha rfl)
    · rw [signed_true,signed_false]
      exact div_neg_of_neg_of_pos hneg hd
  · have hpos : 0 < scalarStep true i := by
      rw [signed_scalar true i hi]
      apply div_pos _ hN
      simpa [signal] using hg
    intro a ha
    cases a
    · rw [signed_false,signed_true]
      exact div_pos hpos hd
    · exact False.elim (ha rfl)

theorem signed_no_uniform_margin (γ : ℝ) (hγ : 0 < γ) :
    ¬ (∀ i : ℕ, 1 < i →
        Margin (logits signedModel (signedStream true) i) true γ ∧
        Margin (logits signedModel (signedStream false) i) false γ) := by
  intro h
  obtain ⟨k,hk⟩ := certificate_vanishing (certificate signedModel) γ hγ
  let i := max k 2
  have hi : 1 < i := by dsimp [i]; omega
  have hm := h i hi
  have hc := hk i (le_max_left k 2) 1 hi _ _ signed_edit
  have hEq := separated_labels _ _ true false γ hm.1 hm.2 hc
  exact (by decide : true ≠ false) hEq

theorem signed_no_uniform_probability (ρ : ℝ) (hρ : 1/2 < ρ) :
    ¬ (∀ i : ℕ, 1 < i →
        ρ ≤ softmax (logits signedModel (signedStream true) i) true ∧
        ρ ≤ softmax (logits signedModel (signedStream false) i) false) := by
  intro h
  have hp : 0 < ρ := by linarith
  have hg : 0 < 2-1/ρ := by
    have h1 : 1/ρ < 2 := (div_lt_iff₀ hp).2 (by linarith)
    linarith
  apply signed_no_uniform_margin (2-1/ρ) hg
  intro i hi
  constructor
  · intro a ha
    exact Risk.probability_gap _ _ _ ha ρ hp (h i hi).1
  · intro a ha
    exact Risk.probability_gap _ _ _ ha ρ hp (h i hi).2

theorem signed_resources :
    signedModel.depth = 1 ∧ (∀ i, signedModel.pos i = fun _ => 0) ∧
    (∀ l : Fin signedModel.depth, (signedModel.blocks l).count = 1) := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro l
  rfl

end
end LTIntRelease.Literature.ModernCausal.S5R
