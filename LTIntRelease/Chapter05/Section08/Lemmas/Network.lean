/- Definition 532: two prefixes, the removal of the component `χ` from all live arguments of the prefix, the
removal contrast, the causal programs with local updates and prefix averages, and the causal transformer
with normalization before the subblocks. -/
import LTIntRelease.Chapter01.Section06.Lemmas.ModernProfile

namespace LTIntRelease.LTInt.Ch5
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### Two prefixes -/

/-- An admissible prefix: the initial symbol stands at the first position and only there. -/
def Admissible {A : Type} (bos : A) (p : List A) : Prop := ∃ q, p = bos :: q ∧ bos ∉ q

/-- Definition 532: the first prefixes `x₁(u,v)` and the second prefixes `x₂(u,v,w) = x₁(u,v) t(w)`. The four
first prefixes have one length `m` and one last word, the eight second ones are distinct, and the two roles
`u`, `v` are given by different positions of the first prefix. -/
structure TwoPrefixes (A : Type) where
  bos : A
  x₁ : Bool × Bool → List A
  t : Bool → List A
  m : ℕ
  len : ∀ s, (x₁ s).length = m
  last : ∃ c, ∀ s, (x₁ s).getLast? = some c
  role : ∀ j : ℕ, (∀ u v v', (x₁ (u, v))[j]? = (x₁ (u, v'))[j]?) ∨
    ∀ u u' v, (x₁ (u, v))[j]? = (x₁ (u', v))[j]?
  t_ne : ∀ w, t w ≠ []
  inj : Function.Injective fun s : (Bool × Bool) × Bool => x₁ s.1 ++ t s.2
  adm : ∀ s : (Bool × Bool) × Bool, Admissible bos (x₁ s.1 ++ t s.2)

/-- The number `1` or `-1` of a sign. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- `χ = uv`. -/
def chi (s : Bool × Bool) : ℝ := sg s.1 * sg s.2

/-- `τ = χ w`. -/
def tau (s : (Bool × Bool) × Bool) : ℝ := chi s.1 * sg s.2

/-- The second prefix `x₂`. -/
def TwoPrefixes.x₂ {A : Type} (ℒ : TwoPrefixes A) (s : (Bool × Bool) × Bool) : List A :=
  ℒ.x₁ s.1 ++ ℒ.t s.2

/-- `E[τ z]` over the eight second prefixes. -/
def tauMean (z : (Bool × Bool) × Bool → ℝ) : ℝ := (∑ s, tau s * z s) / 8

/-! ### Causal networks and the removal -/

/-- One block of a causal network: every position sends a message computed from its state, and the state of
a position is recomputed from it and from the messages of the positions of its prefix. -/
structure CausalLayer (E V : Type*) where
  message : E → V
  step : E → (n : ℕ) → (Fin n → V) → E

/-- A causal network: the state of a token, the blocks and the output. -/
structure CausalNet (A E V O : Type*) where
  depth : ℕ
  embed : A → E
  layer : ℕ → CausalLayer E V
  readout : E → O → ℝ

/-- `f(s) - χ(s) E[χ f]`: the message without its component along `χ`. -/
def removeChi {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Bool × Bool → V) (s : Bool × Bool) : V :=
  f s - chi s • ((1 / 4 : ℝ) • ∑ s', chi s' • f s')

namespace CausalNet
variable {A : Type} {E V O : Type*} [Zero E] (N : CausalNet A E V O)

/-- The state of the last position of the prefix `p` after `k` blocks. -/
def state : ℕ → List A → E
  | 0, p => (p.getLast?).elim 0 N.embed
  | k + 1, p => (N.layer k).step (state k p) p.length
      fun j => (N.layer k).message (state k (p.take (j + 1)))

/-- The state when the component `χ` is removed from every message that the positions of the first prefix
send to the later positions, in all blocks. -/
def stateRem [AddCommGroup V] [Module ℝ V] (ℒ : TwoPrefixes A) (s : Bool × Bool) : ℕ → List A → E
  | 0, p => N.state 0 p
  | k + 1, p => if p.length ≤ ℒ.m then N.state (k + 1) p else
      (N.layer k).step (stateRem ℒ s k p) p.length fun j =>
        if (j : ℕ) + 1 ≤ ℒ.m then
          removeChi (fun s' => (N.layer k).message (N.state k ((ℒ.x₁ s').take (j + 1)))) s
        else (N.layer k).message (stateRem ℒ s k (p.take (j + 1)))

/-- The natural logits at the end of the prefix `p`. -/
def response (p : List A) : O → ℝ := N.readout (N.state N.depth p)

/-- The logits at the end of `x₂` after the removal. -/
def responseRem [AddCommGroup V] [Module ℝ V] (ℒ : TwoPrefixes A) (s : (Bool × Bool) × Bool) : O → ℝ :=
  N.readout (N.stateRem ℒ s.1 N.depth (ℒ.x₂ s))

end CausalNet

/-- The difference of the logits of the responses `a` and `b` in the units `c`. -/
def gap {O : Type*} (a b : O) (c : ℝ) (z : O → ℝ) : ℝ := (z a - z b) / c

/-- Definition 532: the natural contrast `α = E[τ Y(x₂)]`. -/
def CausalNet.alpha {A : Type} {E V O : Type*} [Zero E] (N : CausalNet A E V O) (ℒ : TwoPrefixes A)
    (a b : O) (c : ℝ) : ℝ := tauMean fun s => gap a b c (N.response (ℒ.x₂ s))

/-- Definition 532: the contrast `β = E[τ Y⁻(x₂)]` after the removal. -/
def CausalNet.beta {A : Type} {E V O : Type*} [Zero E] [AddCommGroup V] [Module ℝ V]
    (N : CausalNet A E V O) (ℒ : TwoPrefixes A) (a b : O) (c : ℝ) : ℝ :=
  tauMean fun s => gap a b c (N.responseRem ℒ s)

/-! ### Causal programs -/

/-- The block that transforms the state of each position separately. -/
def updateBlock {E : Type*} [Zero E] (f : E → E) : CausalLayer E E := ⟨fun _ => 0, fun x _ _ => f x⟩

/-- The block that writes into a position the mean of the values over its prefix. -/
def averageBlock {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) : CausalLayer E E :=
  ⟨g, fun x n M => x + (n : ℝ)⁻¹ • ∑ j, M j⟩

/-- Definition 532: a causal program with local updates and prefix averages. -/
def IsCausalProgram {A E O : Type*} [AddCommGroup E] [Module ℝ E] (N : CausalNet A E E O) : Prop :=
  ∀ k < N.depth, (∃ f, N.layer k = updateBlock f) ∨ ∃ g, N.layer k = averageBlock g

/-! ### The transformer -/

/-- A transformer block: RMSNorm, softmax attention with RoPE, the residual connection, RMSNorm, SwiGLU, the
residual connection. The keys and the values are linear in the message, which is the normalized state. -/
def blockLayer {d w : ℕ} (ε : ℝ) (p : BlockSlot d w → ℝ) :
    CausalLayer (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) where
  message x := rmsNorm ε (normGain p false) 0 x
  step x n M :=
    let z := x + attentionMap p (rmsNorm ε (normGain p false) 0 x)
      ((univ : Finset (Fin n)).val.map fun j => (M j, ((j : ℕ) : ℤ) - ((n : ℤ) - 1)))
    z + swigluMap p (rmsNorm ε (normGain p true) 0 z)

/-- The causal transformer with the parameters `θ`: independent blocks, RMSNorm before the subblocks, RoPE as
the common position scheme and an independent linear output. -/
def transformer {A O : Type} {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (θ : Theta A O d L w) :
    CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O where
  depth := L
  embed a := fun j => θ (.inl (a, j))
  layer k := if h : k < L then blockLayer ε (layerWeights θ ⟨k, h⟩) else ⟨fun x => x, fun x _ _ => x⟩
  readout x o := ∑ j, outputMatrix θ o j * rmsNorm ε (finalGain θ) 0 x j

/-- The parameters `θ` with the output matrix `U`. -/
def withOutput {A O : Type} {d L : ℕ} {w : Fin L → ℕ} (θ : Theta A O d L w)
    (U : O → Fin (d + 1) → ℝ) : Theta A O d L w
  | .inl q => θ (.inl q)
  | .inr (.inl q) => U q.1 q.2
  | .inr (.inr q) => θ (.inr (.inr q))

/-! ### Simple facts -/

theorem chi_sq (s : Bool × Bool) : chi s * chi s = 1 := by
  rcases s with ⟨_ | _, _ | _⟩ <;> norm_num [chi, sg]

theorem tau_sq (s : (Bool × Bool) × Bool) : tau s * tau s = 1 := by
  rcases s with ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> norm_num [tau, chi, sg]

theorem chi_ne (s : Bool × Bool) : chi s ≠ 0 := fun h => by
  have := chi_sq s
  rw [h] at this
  norm_num at this

/-- A quantity that depends on one of the two roles has no component along `χ`. -/
theorem sum_chi_role (g : Bool × Bool → ℝ)
    (h : (∀ u v v', g (u, v) = g (u, v')) ∨ ∀ u u' v, g (u, v) = g (u', v)) :
    ∑ s, chi s * g s = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [chi, sg, if_true, Bool.false_eq_true, if_false]
  rcases h with h | h
  · rw [h true true false, h false true false]
    ring
  · rw [h true false true, h true false false]
    ring

theorem tauMean_const_mul (β : ℝ) : tauMean (fun s => β * tau s) = β := by
  have h : ∀ s : (Bool × Bool) × Bool, tau s * (β * tau s) = β := fun s => by
    rw [mul_left_comm, tau_sq, mul_one]
  unfold tauMean
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

section Lists
variable {A : Type}

theorem take_getLast? (p : List A) {j : ℕ} (h : j < p.length) : (p.take (j + 1)).getLast? = p[j]? := by
  rw [List.take_succ, List.getElem?_eq_getElem h, Option.toList_some, List.getLast?_concat]

theorem length_take' (p : List A) {j : ℕ} (h : j < p.length) : (p.take (j + 1)).length = j + 1 := by
  rw [List.length_take]
  exact min_eq_left h

theorem Admissible.of_prefix {bos : A} {p q : List A} (hq : Admissible bos q) (h : p <+: q)
    (hp : p ≠ []) : Admissible bos p := by
  obtain ⟨r, rfl, hr⟩ := hq
  rcases List.prefix_cons_iff.1 h with h | ⟨t, rfl, ht⟩
  · exact absurd h hp
  · exact ⟨t, rfl, fun hb => hr (ht.subset hb)⟩

/-- The sum over the positions of a quantity that is present only at the initial symbol. -/
theorem sum_bos [DecidableEq A] {bos : A} {p : List A} (hp : Admissible bos p) (κ : ℝ) :
    ∑ j : Fin p.length, (if p[(j : ℕ)]? = some bos then κ else 0) = κ := by
  obtain ⟨q, rfl, hq⟩ := hp
  show ∑ j : Fin (q.length + 1), (if (bos :: q)[(j : ℕ)]? = some bos then κ else 0) = κ
  rw [Fin.sum_univ_succ]
  have h : ∀ j : Fin q.length, (if (bos :: q)[((j.succ : Fin (q.length + 1)) : ℕ)]? = some bos then κ else 0) =
      0 := by
    intro j
    rw [Fin.val_succ, List.getElem?_cons_succ, if_neg]
    exact fun h => hq (List.mem_of_getElem? h)
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_const_zero, add_zero]
  simp

/-- The sum of the digits with the weights of their positions determines the list. -/
theorem digits_inj [Fintype A] {B : ℝ} {num : A → ℕ} (hnum : Function.Injective num) {b : ℕ}
    (hb : ∀ a, num a < b) (hB : B = b) : ∀ p q : List A, p.length = q.length →
    ∑ j : Fin p.length, ((p[(j : ℕ)]?).elim 0 fun a => (num a : ℝ)) * B ^ (j : ℕ) =
      ∑ j : Fin q.length, ((q[(j : ℕ)]?).elim 0 fun a => (num a : ℝ)) * B ^ (j : ℕ) → p = q := by
  have key : ∀ p : List A, ∑ j : Fin p.length, ((p[(j : ℕ)]?).elim 0 fun a => (num a : ℝ)) * B ^ (j : ℕ) =
      ((Nat.ofDigits b (p.map num) : ℕ) : ℝ) := by
    intro p
    induction p with
    | nil => simp
    | cons a p ih =>
      show ∑ j : Fin (p.length + 1), (((a :: p)[(j : ℕ)]?).elim 0 fun a => (num a : ℝ)) * B ^ (j : ℕ) = _
      rw [Fin.sum_univ_succ, List.map_cons, Nat.ofDigits_cons]
      rw [Nat.cast_add, Nat.cast_mul, ← ih, Finset.mul_sum, ← hB]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.val_succ, List.getElem?_cons_succ, pow_succ]
        show _ = B * (((p[(j : ℕ)]?).elim 0 fun a => (num a : ℝ)) * B ^ (j : ℕ))
        ring
  intro p
  induction p with
  | nil =>
    intro q hl _
    exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons a p ih =>
    intro q hl h
    cases q with
    | nil => simp at hl
    | cons c q =>
      have hl' : p.length = q.length := by simpa using hl
      rw [key, key, List.map_cons, List.map_cons, Nat.ofDigits_cons, Nat.ofDigits_cons] at h
      have h' : num a + b * Nat.ofDigits b (p.map num) = num c + b * Nat.ofDigits b (q.map num) := by
        exact_mod_cast h
      have hb0 : 0 < b := (Nat.zero_le _).trans_lt (hb a)
      have h1 : num a = num c := by
        have := congrArg (· % b) h'
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb _)] using this
      have h2 : Nat.ofDigits b (p.map num) = Nat.ofDigits b (q.map num) := by
        rw [h1] at h'
        exact Nat.eq_of_mul_eq_mul_left hb0 (Nat.add_left_cancel h')
      rw [hnum h1, ih q hl' (by rw [key, key, h2])]

end Lists

end
end LTIntRelease.LTInt.Ch5
