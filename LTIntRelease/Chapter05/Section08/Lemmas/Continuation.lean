/- The continuation of a causal network after the first prefix as a function of the messages of the first prefix.
The component of these messages along `χ` can be replaced by any multiple; the zero multiple is the removal of
Definition 532. -/
import LTIntRelease.Chapter05.Section08.Lemmas.Network

namespace LTIntRelease.LTInt.Ch5
open Finset
noncomputable section

/-- `E[χ f]`: the component of a message along `χ`. -/
def chiMean {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Bool × Bool → V) : V :=
  (1 / 4 : ℝ) • ∑ s, chi s • f s

theorem take_ne_nil {A : Type} {q : List A} (hq : q ≠ []) {n : ℕ} (hn : 0 < n) : q.take n ≠ [] := by
  cases q with
  | nil => exact absurd rfl hq
  | cons a q =>
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ n => simp

theorem getLast?_append_ne {A : Type} (p : List A) {q : List A} (hq : q ≠ []) :
    (p ++ q).getLast? = q.getLast? := by
  rcases List.eq_nil_or_concat q with h | ⟨r, a, h⟩
  · exact absurd h hq
  · rw [h, List.concat_eq_append, ← List.append_assoc, List.getLast?_concat, List.getLast?_concat]

namespace TwoPrefixes
variable {A : Type} (ℒ : TwoPrefixes A) (s : Bool × Bool) (q : List A)

theorem take_lt {j : ℕ} (hj : j < ℒ.m) : (ℒ.x₁ s ++ q).take (j + 1) = (ℒ.x₁ s).take (j + 1) :=
  List.take_append_of_le_length (by rw [ℒ.len]; exact hj)

theorem take_ge {j : ℕ} (hj : ℒ.m ≤ j) : (ℒ.x₁ s ++ q).take (j + 1) = ℒ.x₁ s ++ q.take (j + 1 - ℒ.m) := by
  rw [List.take_append_eq_append_take, List.take_of_length_le (by rw [ℒ.len]; omega), ℒ.len]

end TwoPrefixes

namespace CausalNet
variable {A : Type} {E V O : Type*} [Zero E] (N : CausalNet A E V O)

/-- The state at the end of the continuation `q` after `k` blocks, when the first `m` positions send the messages
`C k j`: the reader of the complete live boundary after the first prefix. -/
def cont (m : ℕ) (C : ℕ → ℕ → V) : ℕ → List A → E
  | 0, q => (q.getLast?).elim 0 N.embed
  | k + 1, q => (N.layer k).step (cont m C k q) (m + q.length) fun j =>
      if (j : ℕ) < m then C k j else (N.layer k).message (cont m C k (q.take (j + 1 - m)))

/-- The natural messages of the positions of the first prefix `x₁(s)`. -/
def cacheOf (ℒ : TwoPrefixes A) (s : Bool × Bool) (k j : ℕ) : V :=
  (N.layer k).message (N.state k ((ℒ.x₁ s).take (j + 1)))

/-- The messages of the first prefix `x₁(s)` whose component `χ(s)` is replaced by the number `c`. -/
def mixCache [AddCommGroup V] [Module ℝ V] (ℒ : TwoPrefixes A) (s : Bool × Bool) (c : ℝ) (k j : ℕ) : V :=
  removeChi (fun s' => N.cacheOf ℒ s' k j) s + c • chiMean fun s' => N.cacheOf ℒ s' k j

/-- The logits at the end of the continuation `q` of `x₁(s)` when the component `χ(s)` of the messages of the first
prefix is replaced by `c`. -/
def readMix [AddCommGroup V] [Module ℝ V] (ℒ : TwoPrefixes A) (s : Bool × Bool) (c : ℝ) (q : List A) : O → ℝ :=
  N.readout (N.cont ℒ.m (N.mixCache ℒ s c) N.depth q)

theorem cont_congr {m K : ℕ} {C C' : ℕ → ℕ → V} (h : ∀ k < K, ∀ j < m, C k j = C' k j) :
    ∀ k ≤ K, ∀ q, N.cont m C k q = N.cont m C' k q := by
  intro k
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro hk q
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    show (N.layer k).step (N.cont m C k q) _ _ = (N.layer k).step (N.cont m C' k q) _ _
    rw [ih hk' q]
    refine congrArg ((N.layer k).step _ _) (funext fun j => ?_)
    by_cases hj : (j : ℕ) < m
    · rw [if_pos hj, if_pos hj, h k hk j hj]
    · rw [if_neg hj, if_neg hj, ih hk']

theorem cont_step (ℒ : TwoPrefixes A) (s : Bool × Bool) (C : ℕ → ℕ → V) (k : ℕ) (q : List A) :
    N.cont ℒ.m C (k + 1) q = (N.layer k).step (N.cont ℒ.m C k q) (ℒ.x₁ s ++ q).length fun j =>
      if (j : ℕ) < ℒ.m then C k j else (N.layer k).message (N.cont ℒ.m C k (q.take (j + 1 - ℒ.m))) := by
  have h : ∀ (x : E) (g : ℕ → V) (n n' : ℕ), n = n' →
      (N.layer k).step x n (fun j => g j) = (N.layer k).step x n' fun j => g j := by
    rintro x g n _ rfl
    rfl
  exact h _ (fun j => if j < ℒ.m then C k j else (N.layer k).message (N.cont ℒ.m C k (q.take (j + 1 - ℒ.m)))) _ _
    (by rw [List.length_append, ℒ.len])

theorem cont_zero (ℒ : TwoPrefixes A) (s : Bool × Bool) (C : ℕ → ℕ → V) {q : List A} (hq : q ≠ []) :
    N.cont ℒ.m C 0 q = N.state 0 (ℒ.x₁ s ++ q) := by
  show (q.getLast?).elim 0 N.embed = ((ℒ.x₁ s ++ q).getLast?).elim 0 N.embed
  rw [getLast?_append_ne _ hq]

/-- With the natural messages of the first prefix the continuation is the natural computation. -/
theorem cont_natural (ℒ : TwoPrefixes A) (s : Bool × Bool) :
    ∀ k q, q ≠ [] → N.cont ℒ.m (N.cacheOf ℒ s) k q = N.state k (ℒ.x₁ s ++ q) := by
  intro k
  induction k with
  | zero => exact fun q hq => N.cont_zero ℒ s _ hq
  | succ k ih =>
    intro q hq
    rw [N.cont_step ℒ s, ih q hq]
    show _ = (N.layer k).step (N.state k (ℒ.x₁ s ++ q)) (ℒ.x₁ s ++ q).length _
    refine congrArg ((N.layer k).step _ _) (funext fun j => ?_)
    by_cases hj : (j : ℕ) < ℒ.m
    · rw [if_pos hj, ℒ.take_lt s q hj]
      rfl
    · rw [if_neg hj, ih _ (take_ne_nil hq (by omega)), ℒ.take_ge s q (not_lt.1 hj)]

variable [AddCommGroup V] [Module ℝ V]

/-- The component replaced by its own value gives the natural messages. -/
theorem mixCache_self (ℒ : TwoPrefixes A) (s : Bool × Bool) : N.mixCache ℒ s (chi s) = N.cacheOf ℒ s := by
  funext k j
  show N.cacheOf ℒ s k j - chi s • chiMean (fun s' => N.cacheOf ℒ s' k j) + _ = _
  rw [sub_add_cancel]

/-- The removal of Definition 532 is the replacement of the component by zero. -/
theorem stateRem_eq_cont (ℒ : TwoPrefixes A) (s : Bool × Bool) :
    ∀ k q, q ≠ [] → N.stateRem ℒ s k (ℒ.x₁ s ++ q) = N.cont ℒ.m (N.mixCache ℒ s 0) k q := by
  intro k
  induction k with
  | zero => exact fun q hq => (N.cont_zero ℒ s _ hq).symm
  | succ k ih =>
    intro q hq
    have hl : ¬ (ℒ.x₁ s ++ q).length ≤ ℒ.m := by
      have := List.length_pos_iff.2 hq
      rw [List.length_append, ℒ.len]
      omega
    rw [N.cont_step ℒ s, stateRem, if_neg hl, ih q hq]
    refine congrArg ((N.layer k).step _ _) (funext fun j => ?_)
    by_cases hj : (j : ℕ) < ℒ.m
    · rw [if_pos hj, if_pos (Nat.succ_le_of_lt hj), mixCache, zero_smul, add_zero]
      rfl
    · rw [if_neg hj, if_neg (by omega), ℒ.take_ge s q (not_lt.1 hj), ih _ (take_ne_nil hq (by omega))]

/-- The logits after the removal are the logits after the replacement of the component by zero. -/
theorem responseRem_eq (ℒ : TwoPrefixes A) (s : (Bool × Bool) × Bool) :
    N.responseRem ℒ s = N.readMix ℒ s.1 0 (ℒ.t s.2) :=
  congrArg N.readout (N.stateRem_eq_cont ℒ s.1 N.depth (ℒ.t s.2) (ℒ.t_ne _))

/-- With its own component the first prefix gives the natural logits. -/
theorem readMix_self (ℒ : TwoPrefixes A) (s : (Bool × Bool) × Bool) :
    N.readMix ℒ s.1 (chi s.1) (ℒ.t s.2) = N.response (ℒ.x₂ s) := by
  unfold readMix
  rw [mixCache_self, cont_natural _ _ _ _ _ (ℒ.t_ne _)]
  rfl

end CausalNet

theorem mixCache_apply {A O : Type} {D : ℕ} (N : CausalNet A (Fin D → ℝ) (Fin D → ℝ) O) (ℒ : TwoPrefixes A)
    (s : Bool × Bool) (c : ℝ) (k j : ℕ) (i : Fin D) : N.mixCache ℒ s c k j i =
      N.cacheOf ℒ s k j i + (c - chi s) * (1 / 4 * ∑ s', chi s' * N.cacheOf ℒ s' k j i) := by
  simp only [CausalNet.mixCache, removeChi, chiMean, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  ring

/-- The replacement of the component does not change the states as long as the read coordinate of the messages is a
function of the position and the token. -/
theorem cont_eq_state {A O : Type} {D : ℕ} (N : CausalNet A (Fin D → ℝ) (Fin D → ℝ) O) (ℒ : TwoPrefixes A)
    (G : Set (List A)) (hG : ∀ p ∈ G, ∀ j < p.length, p.take (j + 1) ∈ G) (hx : ∀ s, ℒ.x₁ s ∈ G)
    (k : ℕ) (src : Fin D) (F : ℕ → Option A → ℝ)
    (hval : ∀ q ∈ G, (N.layer k).message (N.state k q) src = F q.length q.getLast?)
    (hdep : ∀ p ∈ G, ∀ M : Fin p.length → Fin D → ℝ,
      (∀ j, M j src = (N.layer k).message (N.state k (p.take (j + 1))) src) →
        (N.layer k).step (N.state k p) p.length M = N.state (k + 1) p) (s : Bool × Bool) (c : ℝ)
    (hprev : ∀ q, q ≠ [] → ℒ.x₁ s ++ q ∈ G → N.cont ℒ.m (N.mixCache ℒ s c) k q = N.state k (ℒ.x₁ s ++ q)) :
    ∀ q, q ≠ [] → ℒ.x₁ s ++ q ∈ G → N.cont ℒ.m (N.mixCache ℒ s c) (k + 1) q = N.state (k + 1) (ℒ.x₁ s ++ q) := by
  intro q hq hp
  rw [N.cont_step ℒ s, hprev q hq hp]
  refine hdep _ hp _ fun j => ?_
  by_cases hj : (j : ℕ) < ℒ.m
  · simp only [if_pos hj]
    have hl : ∀ s', (j : ℕ) < (ℒ.x₁ s').length := fun s' => by rw [ℒ.len]; exact hj
    have h1 : ∀ s', N.cacheOf ℒ s' k j src = F (j + 1) ((ℒ.x₁ s')[(j : ℕ)]?) := fun s' => by
      show (N.layer k).message (N.state k ((ℒ.x₁ s').take (j + 1))) src = _
      rw [hval _ (hG _ (hx s') _ (hl s')), length_take' _ (hl s'), take_getLast? _ (hl s')]
    have h2 : ∑ s', chi s' * N.cacheOf ℒ s' k j src = 0 := by
      refine sum_chi_role _ ?_
      rcases ℒ.role j with h | h
      · exact Or.inl fun u v v' => by rw [h1, h1, h u v v']
      · exact Or.inr fun u u' v => by rw [h1, h1, h u u' v]
    rw [mixCache_apply, h2, mul_zero, mul_zero, add_zero, ℒ.take_lt s q hj]
    rfl
  · simp only [if_neg hj]
    rw [hprev _ (take_ne_nil hq (by omega)) (by rw [← ℒ.take_ge s q (not_lt.1 hj)]; exact hG _ hp _ j.2),
      ℒ.take_ge s q (not_lt.1 hj)]

/-- The two replacements of the component `χ(s)` that differ from its own value: zero and the opposite value. -/
def side (s : Bool × Bool) (b : Bool) : ℝ := if b then -chi s else 0

theorem side_ne (s : Bool × Bool) (b : Bool) : side s b ≠ chi s := by
  have h := chi_ne s
  cases b
  · exact fun e => h e.symm
  · intro e
    have e' : -chi s = chi s := e
    exact h (by linarith)

theorem side_inj (s : Bool × Bool) {b b' : Bool} (h : side s b = side s b') : b = b' := by
  have h0 := chi_ne s
  cases b <;> cases b'
  · rfl
  · have h' : (0 : ℝ) = -chi s := h
    exact absurd (by linarith) h0
  · have h' : -chi s = (0 : ℝ) := h
    exact absurd (by linarith) h0
  · rfl

theorem sum_at {n m : ℕ} (h0 : 0 < m) (hm : m ≤ n) (c : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = m then c else 0) = c := by
  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin n)]
  · exact if_pos (Nat.sub_add_cancel h0)
  · intro j _ hj
    refine if_neg fun h => hj (Fin.ext ?_)
    show (j : ℕ) = m - 1
    omega
  · exact fun h => absurd (Finset.mem_univ _) h

end
end LTIntRelease.LTInt.Ch5
