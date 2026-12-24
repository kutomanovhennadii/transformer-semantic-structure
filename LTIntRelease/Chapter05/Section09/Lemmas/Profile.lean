/- Definitions and helper lemmas of Theorem 550, items 2 and 3, and of Theorems 552 and 555: a rectangular table of
prefixes of a causal network, the messages that the first prefix sends to the later positions, their removal at
the boundary and at the place of the write, and the smooth dependence on the parameters. -/
import LTIntRelease.Chapter05.Section09.Lemmas.Threshold
import LTIntRelease.Chapter05.Section08.Lemmas.Optima

namespace LTIntRelease.LTInt.Ch5
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### The table of prefixes -/

/-- The lower prefixes `x₁(x)` of one length `m`, the continuations `t(c)` and the upper prefixes
`x₂(x,c) = x₁(x) t(c)`. All upper prefixes are distinct, and each of them passes through exactly one lower prefix. -/
structure RowPrefixes (A X C : Type) where
  bos : A
  x₁ : X → List A
  t : C → List A
  m : ℕ
  m_pos : 0 < m
  len : ∀ x, (x₁ x).length = m
  t_ne : ∀ c, t c ≠ []
  inj : Function.Injective fun p : X × C => x₁ p.1 ++ t p.2
  adm : ∀ p : X × C, Admissible bos (x₁ p.1 ++ t p.2)

/-- The upper prefix `x₂`. -/
def RowPrefixes.x₂ {A X C : Type} (𝒬 : RowPrefixes A X C) (p : X × C) : List A := 𝒬.x₁ p.1 ++ 𝒬.t p.2

/-- Definition 553: the rectangular table of prefixes `x₁(u,v)`, in which the roles `u`, `v` are given by different
positions. -/
structure RectPrefixes (A U V C : Type) extends RowPrefixes A (U × V) C where
  role : ∀ j : ℕ, (∀ u v v', (x₁ (u, v))[j]? = (x₁ (u, v'))[j]?) ∨
    ∀ u u' v, (x₁ (u, v))[j]? = (x₁ (u', v))[j]?

/-! ### The removal of a component -/

section Component
variable {X : Type} [Fintype X] [Nonempty X]

theorem removed_coord {ι : Type*} (ξ : X → ℝ) (f : X → ι → ℝ) (x : X) (i : ι) :
    removed (uniformWeight X) ξ f x i =
      f x i - ξ x * ((Fintype.card X : ℝ)⁻¹ * ∑ x', ξ x' * f x' i) := by
  have h : (∑ x', ((uniformWeight X).mass x' * ξ x') • f x') i =
      (Fintype.card X : ℝ)⁻¹ * ∑ x', ξ x' * f x' i := by
    rw [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => mul_assoc _ _ _
  show f x i - ξ x * (∑ x', ((uniformWeight X).mass x' * ξ x') • f x') i = _
  rw [h]

theorem removed_multiple {ι : Type*} {ξ : X → ℝ} (hu : ∑ x, ξ x ^ 2 = Fintype.card X) {f : X → ι → ℝ} {i : ι}
    {a : ℝ} (h : ∀ x, f x i = a * ξ x) (x : X) : removed (uniformWeight X) ξ f x i = 0 := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∑ x', ξ x' * f x' i = a * Fintype.card X := by
    rw [← hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by rw [h x']; ring
  rw [removed_coord, h1, h x]
  field_simp
  ring

end Component

/-- A quantity that depends on one of the two roles has no component along the joint contrast. -/
theorem sum_role {U V : Type} [Fintype U] [Fintype V] {ξ : U × V → ℝ} (hl : ∀ u, ∑ v, ξ (u, v) = 0)
    (hr : ∀ v, ∑ u, ξ (u, v) = 0) (g : U × V → ℝ)
    (h : (∀ u v v', g (u, v) = g (u, v')) ∨ ∀ u u' v, g (u, v) = g (u', v)) : ∑ x, ξ x * g x = 0 := by
  rw [Fintype.sum_prod_type]
  rcases h with h | h
  · refine Finset.sum_eq_zero fun u _ => ?_
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact Finset.sum_of_isEmpty _
    · rw [Finset.sum_congr rfl fun v _ => by rw [h u v v₀], ← Finset.sum_mul, hl, zero_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
    · exact Finset.sum_of_isEmpty _
    · rw [Finset.sum_congr rfl fun u _ => by rw [h u u₀ v], ← Finset.sum_mul, hr, zero_mul]

/-! ### The messages of the first prefix and their removal -/

namespace CausalNet

section Defs
variable {A : Type} {E M O : Type*} [Zero E] (N : CausalNet A E M O)

/-- The message that the position `j` of the prefix `x` sends in the block `k`. -/
def sent (x : List A) (k j : ℕ) : M := (N.layer k).message (N.state k (x.take (j + 1)))

/-- The state when the first `m` positions send the messages `I` to the later positions. -/
def stateCut (m : ℕ) (I : ℕ → ℕ → M) : ℕ → List A → E
  | 0, p => N.state 0 p
  | k + 1, p => if p.length ≤ m then N.state (k + 1) p else
      (N.layer k).step (stateCut m I k p) p.length fun j =>
        if (j : ℕ) + 1 ≤ m then I k j else (N.layer k).message (stateCut m I k (p.take (j + 1)))

/-- The logits at the end of `p` when the first `m` positions send the messages `I`. -/
def responseCut (m : ℕ) (I : ℕ → ℕ → M) (p : List A) : O → ℝ := N.readout (N.stateCut m I N.depth p)

/-- The state when the state of the position `m` after the block `kw` is replaced by `Z`. -/
def stateEarly (kw m : ℕ) (Z : E) : ℕ → List A → E
  | 0, p => N.state 0 p
  | k + 1, p => if p.length < m then N.state (k + 1) p else if p.length = m ∧ k = kw then Z else
      (N.layer k).step (stateEarly kw m Z k p) p.length fun j =>
        (N.layer k).message (stateEarly kw m Z k (p.take (j + 1)))

end Defs

section Removal
variable {A U V C : Type} [Fintype U] [Fintype V] [Nonempty (U × V)] {E M O : Type*} [AddCommGroup E]
  [Module ℝ E] [AddCommGroup M] [Module ℝ M] (N : CausalNet A E M O) (𝒬 : RectPrefixes A U V C) (ξ : U × V → ℝ)

/-- The logits at the end of `x₂` when the component `ξ` is removed from all messages that the first prefix
sends to the later positions. -/
def responseOff (p : (U × V) × C) : O → ℝ :=
  N.responseCut 𝒬.m (fun k j => removed (uniformWeight (U × V)) ξ (fun x => N.sent (𝒬.x₁ x) k j) p.1) (𝒬.x₂ p)

/-- The state of the last position of the first prefix when the component `ξ` is removed from the vector that
the block `kw` writes there. -/
def earlyState (kw : ℕ) (x : U × V) : E := N.state kw (𝒬.x₁ x) +
  removed (uniformWeight (U × V)) ξ (fun x' => N.state (kw + 1) (𝒬.x₁ x') - N.state kw (𝒬.x₁ x')) x

/-- The logits at the end of `x₂` after the early removal: at the very place where the block `kw` writes. -/
def responseEarly (kw : ℕ) (p : (U × V) × C) : O → ℝ :=
  N.readout (N.stateEarly kw 𝒬.m (N.earlyState 𝒬 ξ kw p.1) N.depth (𝒬.x₂ p))

end Removal

section Facts
variable {A : Type} {E M O : Type*} [Zero E] (N : CausalNet A E M O) {m : ℕ}

/-- With the messages of the prefix itself the states are the natural ones. -/
theorem stateCut_sent (x : List A) : ∀ k p, p.length ≤ m ∨ p.take m = x →
    N.stateCut m (N.sent x) k p = N.state k p := by
  intro k
  induction k with
  | zero => exact fun p _ => rfl
  | succ k ih =>
    intro p hp
    by_cases h : p.length ≤ m
    · exact if_pos h
    · have hx := hp.resolve_left h
      have e : N.stateCut m (N.sent x) (k + 1) p = (N.layer k).step (N.stateCut m (N.sent x) k p) p.length
          fun j => if (j : ℕ) + 1 ≤ m then N.sent x k j else
            (N.layer k).message (N.stateCut m (N.sent x) k (p.take (j + 1))) := if_neg h
      rw [e, ih p hp]
      show _ = (N.layer k).step (N.state k p) p.length fun j => (N.layer k).message (N.state k (p.take (j + 1)))
      congr 1
      funext j
      by_cases hj : (j : ℕ) + 1 ≤ m
      · rw [if_pos hj, ← hx, sent, List.take_take, min_eq_left hj]
      · rw [if_neg hj, ih _ (Or.inr (by rw [List.take_take, min_eq_left (by omega), hx]))]

/-- After the first prefix the states depend only on its messages and on the continuation. -/
theorem stateCut_congr {K : ℕ} {I I' : ℕ → ℕ → M} (hI : ∀ k < K, ∀ j < m, I k j = I' k j) {x x' : List A}
    (hx : x.length = m) (hx' : x'.length = m) : ∀ k ≤ K, ∀ r ≠ [],
      N.stateCut m I k (x ++ r) = N.stateCut m I' k (x' ++ r) := by
  intro k
  induction k with
  | zero =>
    intro _ r hr
    obtain ⟨a, ha⟩ : ∃ a, r.getLast? = some a :=
      Option.ne_none_iff_exists'.1 fun h => hr (List.getLast?_eq_none_iff.1 h)
    show ((x ++ r).getLast?).elim 0 N.embed = ((x' ++ r).getLast?).elim 0 N.embed
    rw [List.getLast?_append, List.getLast?_append, ha]
    rfl
  | succ k ih =>
    intro hk r hr
    have hr0 : 0 < r.length := List.length_pos_iff.2 hr
    have l1 : ¬ (x ++ r).length ≤ m := by rw [List.length_append]; omega
    have l2 : ¬ (x' ++ r).length ≤ m := by rw [List.length_append]; omega
    have hlen : (x ++ r).length = (x' ++ r).length := by rw [List.length_append, List.length_append, hx, hx']
    have e1 : N.stateCut m I (k + 1) (x ++ r) = (N.layer k).step (N.stateCut m I k (x ++ r)) (x ++ r).length
        fun j => if (j : ℕ) + 1 ≤ m then I k j else
          (N.layer k).message (N.stateCut m I k ((x ++ r).take (j + 1))) := if_neg l1
    have e2 : N.stateCut m I' (k + 1) (x' ++ r) = (N.layer k).step (N.stateCut m I' k (x' ++ r)) (x' ++ r).length
        fun j => if (j : ℕ) + 1 ≤ m then I' k j else
          (N.layer k).message (N.stateCut m I' k ((x' ++ r).take (j + 1))) := if_neg l2
    have hf : (fun j : ℕ => if j + 1 ≤ m then I k j else
        (N.layer k).message (N.stateCut m I k ((x ++ r).take (j + 1)))) =
        fun j : ℕ => if j + 1 ≤ m then I' k j else
          (N.layer k).message (N.stateCut m I' k ((x' ++ r).take (j + 1))) := by
      funext j
      by_cases hj : j + 1 ≤ m
      · rw [if_pos hj, if_pos hj, hI k hk j hj]
      · have hr' : r.take (j + 1 - m) ≠ [] := by
          refine List.length_pos_iff.1 ?_
          rw [List.length_take]
          exact lt_min (by omega) hr0
        have hcut : ∀ y : List A, y.length = m → (y ++ r).take (j + 1) = y ++ r.take (j + 1 - m) := by
          intro y hy
          have h1 : y.take (j + 1) = y := List.take_of_length_le (by omega)
          rw [List.take_append_eq_append_take, h1, hy]
        rw [if_neg hj, if_neg hj, hcut x hx, hcut x' hx', ih (by omega) _ hr']
    have hs : ∀ (n n' : ℕ) (s : E) (f g : ℕ → M), n = n' → f = g →
        (N.layer k).step s n (fun j => f j) = (N.layer k).step s n' fun j => g j := by
      rintro n _ s f _ rfl rfl
      rfl
    rw [e1, e2, ih (by omega) r hr]
    exact hs _ _ _ _ _ hlen hf

/-- Before the place of the write the early removal changes nothing. -/
theorem stateEarly_eq {kw : ℕ} (Z : E) : ∀ k ≤ kw, ∀ p, N.stateEarly kw m Z k p = N.state k p := by
  intro k
  induction k with
  | zero => exact fun _ p => rfl
  | succ k ih =>
    intro hk p
    by_cases h : p.length < m
    · exact if_pos h
    · have e : N.stateEarly kw m Z (k + 1) p = (N.layer k).step (N.stateEarly kw m Z k p) p.length fun j =>
          (N.layer k).message (N.stateEarly kw m Z k (p.take (j + 1))) :=
        (if_neg h).trans (if_neg fun h' => by omega)
      rw [e, ih (by omega) p]
      simp only [ih (by omega)]
      rfl

theorem stateEarly_other {kw : ℕ} (Z : E) {p : List A} (hp : p.length ≠ m) :
    N.stateEarly kw m Z (kw + 1) p = N.state (kw + 1) p := by
  by_cases h : p.length < m
  · exact if_pos h
  · have e : N.stateEarly kw m Z (kw + 1) p = (N.layer kw).step (N.stateEarly kw m Z kw p) p.length fun j =>
        (N.layer kw).message (N.stateEarly kw m Z kw (p.take (j + 1))) :=
      (if_neg h).trans (if_neg fun h' => hp h'.1)
    rw [e, N.stateEarly_eq Z kw le_rfl p]
    simp only [N.stateEarly_eq Z kw le_rfl]
    rfl

theorem stateEarly_place {kw : ℕ} (Z : E) {p : List A} (hp : p.length = m) :
    N.stateEarly kw m Z (kw + 1) p = Z :=
  (if_neg (by omega)).trans (if_pos ⟨hp, rfl⟩)

theorem stateEarly_later {kw k : ℕ} (hk : kw < k) (Z : E) {p : List A} (hp : m < p.length) :
    N.stateEarly kw m Z (k + 1) p = (N.layer k).step (N.stateEarly kw m Z k p) p.length fun j =>
      (N.layer k).message (N.stateEarly kw m Z k (p.take (j + 1))) :=
  (if_neg (by omega)).trans (if_neg fun h => by omega)

end Facts

end CausalNet

/-! ### Smooth dependence on the parameters -/

section Smooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {A O : Type} {d L : ℕ}
  {w : Fin L → ℕ} {ε : ℝ} {θ : F → Theta A O d L w}

theorem removed_contDiff {X : Type} [Fintype X] (μ : FinWeight X) (ξ : X → ℝ) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : F → X → W} (hf : ∀ s, ContDiff ℝ n fun y => f y s) (s : X) :
    ContDiff ℝ n fun y => removed μ ξ (f y) s :=
  (hf s).sub ((ContDiff.sum fun s' _ => (hf s').const_smul (μ.mass s' * ξ s')).const_smul (ξ s))

theorem sent_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (x : List A) (k j : ℕ) :
    ContDiff ℝ n fun y => (transformer ε (θ y)).sent x k j :=
  message_contDiff hε hθ k (state_contDiff hε hθ k _)

theorem stateCut_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (m : ℕ)
    {I : F → ℕ → ℕ → Fin (d + 1) → ℝ} (hI : ∀ k j, ContDiff ℝ n fun y => I y k j) :
    ∀ k p, ContDiff ℝ n fun y => (transformer ε (θ y)).stateCut m (I y) k p := by
  intro k
  induction k with
  | zero => exact fun p => state_contDiff hε hθ 0 p
  | succ k ih =>
    intro p
    by_cases hp : p.length ≤ m
    · have e : ∀ y, (transformer ε (θ y)).stateCut m (I y) (k + 1) p = (transformer ε (θ y)).state (k + 1) p :=
        fun y => if_pos hp
      simp only [e]
      exact state_contDiff hε hθ (k + 1) p
    · have e : ∀ y, (transformer ε (θ y)).stateCut m (I y) (k + 1) p =
          ((transformer ε (θ y)).layer k).step ((transformer ε (θ y)).stateCut m (I y) k p) p.length fun j =>
            if (j : ℕ) + 1 ≤ m then I y k j else ((transformer ε (θ y)).layer k).message
              ((transformer ε (θ y)).stateCut m (I y) k (p.take (j + 1))) := fun y => if_neg hp
      simp only [e]
      refine step_contDiff hε hθ k p.length (ih p) fun j => ?_
      by_cases hj : (j : ℕ) + 1 ≤ m
      · simp only [if_pos hj]
        exact hI k j
      · simp only [if_neg hj]
        exact message_contDiff hε hθ k (ih _)

theorem stateEarly_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (kw m : ℕ)
    {Z : F → Fin (d + 1) → ℝ} (hZ : ContDiff ℝ n Z) :
    ∀ k p, ContDiff ℝ n fun y => (transformer ε (θ y)).stateEarly kw m (Z y) k p := by
  intro k
  induction k with
  | zero => exact fun p => state_contDiff hε hθ 0 p
  | succ k ih =>
    intro p
    by_cases hp : p.length < m
    · have e : ∀ y, (transformer ε (θ y)).stateEarly kw m (Z y) (k + 1) p =
          (transformer ε (θ y)).state (k + 1) p := fun y => if_pos hp
      simp only [e]
      exact state_contDiff hε hθ (k + 1) p
    · by_cases hk : p.length = m ∧ k = kw
      · have e : ∀ y, (transformer ε (θ y)).stateEarly kw m (Z y) (k + 1) p = Z y := fun y =>
          (if_neg hp).trans (if_pos hk)
        simp only [e]
        exact hZ
      · have e : ∀ y, (transformer ε (θ y)).stateEarly kw m (Z y) (k + 1) p =
            ((transformer ε (θ y)).layer k).step ((transformer ε (θ y)).stateEarly kw m (Z y) k p) p.length
              fun j => ((transformer ε (θ y)).layer k).message
                ((transformer ε (θ y)).stateEarly kw m (Z y) k (p.take (j + 1))) := fun y =>
          (if_neg hp).trans (if_neg hk)
        simp only [e]
        exact step_contDiff hε hθ k p.length (ih p) fun j => message_contDiff hε hθ k (ih _)

variable {U V C : Type} [Fintype U] [Fintype V] [Nonempty (U × V)] (𝒬 : RectPrefixes A U V C) (ξ : U × V → ℝ)

theorem responseOff_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (p : (U × V) × C) (o : O) :
    ContDiff ℝ n fun y => (transformer ε (θ y)).responseOff 𝒬 ξ p o :=
  readout_contDiff hε hθ (stateCut_contDiff hε hθ 𝒬.m
    (fun k j => removed_contDiff _ ξ (fun x => sent_contDiff hε hθ (𝒬.x₁ x) k j) p.1) L (𝒬.x₂ p)) o

theorem responseEarly_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (kw : ℕ)
    (p : (U × V) × C) (o : O) : ContDiff ℝ n fun y => (transformer ε (θ y)).responseEarly 𝒬 ξ kw p o :=
  readout_contDiff hε hθ (stateEarly_contDiff hε hθ kw 𝒬.m ((state_contDiff hε hθ kw _).add
    (removed_contDiff _ ξ (fun x => (state_contDiff hε hθ (kw + 1) (𝒬.x₁ x)).sub
      (state_contDiff hε hθ kw (𝒬.x₁ x))) p.1)) L (𝒬.x₂ p)) o

end Smooth

end
end LTIntRelease.LTInt.Ch5
