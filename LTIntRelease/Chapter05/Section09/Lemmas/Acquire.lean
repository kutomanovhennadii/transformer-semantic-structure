/- Helper lemmas of Theorem 550, items 2 and 3, and of Theorems 552 and 555: the internal weights `θ₁` of a
transformer of three blocks whose second block writes the code `ξ` of the first step, and the weights `θ₀` that
differ from them only by the zero matrix of this write. For both weights the output matrix alone gives any natural
logits together with any logits after the removal of the code. The construction is made for any table of rows and
any removal that keeps the functions of one position and annihilates the code (`exists_acquire_rows`); besides the
code it writes given record coordinates, which Theorem 668 uses. -/
import LTIntRelease.Chapter05.Section09.Lemmas.Profile
import LTIntRelease.Chapter05.Section08.Lemmas.Realization

namespace LTIntRelease.LTInt.Ch5
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### The norm of a code state -/

theorem st_sq {N : ℕ} (x : Fin 8 → ℝ) : ∑ j, (st x : Fin (N + 7 + 1) → ℝ) j ^ 2 = ∑ i, x i ^ 2 := by
  refine (Fintype.sum_of_injective (co : Fin 8 → Fin (N + 7 + 1)) (fun i j h => co_inj.1 h) _ _
    (fun j hj => ?_) fun i => ?_).symm
  · have h : ¬ j.val < 8 := fun h => hj ⟨⟨j.val, h⟩, rfl⟩
    have h1 : (st x : Fin (N + 7 + 1) → ℝ) j = 0 := dif_neg h
    rw [h1, zero_pow two_ne_zero]
  · rw [st_co]

theorem codeState_sq {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} (bos : A) (o : Option A)
    (r c b h m : ℝ) : ∑ j, (codeState bos o r c b h m : Fin (N + 7 + 1) → ℝ) j ^ 2 =
      ∑ j, (codeState bos o r c b 0 0 : Fin (N + 7 + 1) → ℝ) j ^ 2 + (h ^ 2 + m ^ 2) := by
  have hv : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : ℝ, ∑ i, (![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → ℝ) i ^ 2 =
      a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    rw [Fin.sum_univ_eight]
    rfl
  unfold codeState
  rw [st_sq, st_sq, hv, hv]
  ring

theorem co_ne_hot {N : ℕ} (i : Fin 8) (j : Fin N) : (co i : Fin (N + 7 + 1)) ≠ hot j := fun h => by
  have h1 : i.val = 8 + j.val := congrArg Fin.val h
  have h2 := i.2
  omega

/-! ### All prefixes of the given texts -/

/-- All nonempty prefixes of the given prefixes. -/
def allPrefixes {A : Type} [DecidableEq A] (P : Finset (List A)) : Finset (List A) :=
  (P.biUnion fun p => p.inits.toFinset).filter (· ≠ [])

theorem mem_allPrefixes {A : Type} [DecidableEq A] {P : Finset (List A)} {p : List A} :
    p ∈ allPrefixes P ↔ (∃ q ∈ P, p <+: q) ∧ p ≠ [] := by
  simp only [allPrefixes, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

/-! ### The internal weights without the write -/

section Drop
variable {A O : Type} {d L : ℕ} {w : Fin L → ℕ}

/-- The parameters in which the last matrix of the fully connected part of the block `l₀` is zero. -/
def dropWrite (l₀ : Fin L) (θ : Theta A O d L w) : Theta A O d L w
  | .inl q => θ (.inl q)
  | .inr (.inl q) => θ (.inr (.inl q))
  | .inr (.inr (.inl q)) => θ (.inr (.inr (.inl q)))
  | .inr (.inr (.inr ⟨l, s⟩)) => if l = l₀ then noDown (layerWeights θ l) s else layerWeights θ l s

end Drop

/-! ### The boundary before the write -/

/-- The removal from the messages does not change the next state as long as the read coordinate of the messages is
a function of the position and the token. -/
theorem cut_eq_nat {A O X C : Type} {D : ℕ}
    (N : CausalNet A (Fin D → ℝ) (Fin D → ℝ) O) (𝒬 : RowPrefixes A X C) {rem : (X → ℝ) → X → ℝ}
    (hrem : ∀ (j : ℕ) (g : Option A → ℝ) x, rem (fun x => g (𝒬.x₁ x)[j]?) x = g (𝒬.x₁ x)[j]?)
    (G : Set (List A)) (hG : ∀ p ∈ G, ∀ j < p.length, p.take (j + 1) ∈ G) (hx : ∀ x, 𝒬.x₁ x ∈ G)
    (k : ℕ) (src : Fin D) (F : ℕ → Option A → ℝ)
    (hval : ∀ q ∈ G, (N.layer k).message (N.state k q) src = F q.length q.getLast?)
    (hdep : ∀ p ∈ G, ∀ M : Fin p.length → Fin D → ℝ,
      (∀ j, M j src = (N.layer k).message (N.state k (p.take (j + 1))) src) →
        (N.layer k).step (N.state k p) p.length M = N.state (k + 1) p) (x : X)
    (hprev : ∀ p ∈ G, 𝒬.m < p.length → p.take 𝒬.m = 𝒬.x₁ x →
      N.stateCut 𝒬.m (fun k j i => rem (fun x => N.sent (𝒬.x₁ x) k j i) x) k p =
        N.state k p) :
    ∀ p ∈ G, 𝒬.m < p.length → p.take 𝒬.m = 𝒬.x₁ x →
      N.stateCut 𝒬.m (fun k j i => rem (fun x => N.sent (𝒬.x₁ x) k j i) x) (k + 1) p =
        N.state (k + 1) p := by
  intro p hp hm hs
  refine (if_neg (not_le.2 hm)).trans ?_
  rw [hprev p hp hm hs]
  refine hdep p hp _ fun j => ?_
  by_cases hj : (j : ℕ) + 1 ≤ 𝒬.m
  · have hlj : ∀ x', (j : ℕ) < (𝒬.x₁ x').length := fun x' => by rw [𝒬.len]; exact hj
    have h1 : ∀ x', N.sent (𝒬.x₁ x') k j src = F (j + 1) ((𝒬.x₁ x')[(j : ℕ)]?) := fun x' => by
      rw [CausalNet.sent, hval _ (hG _ (hx x') _ (hlj x')), length_take' _ (hlj x'), take_getLast? _ (hlj x')]
    have h2 : (fun x' => N.sent (𝒬.x₁ x') k j src) = fun x' => F (j + 1) (𝒬.x₁ x')[(j : ℕ)]? := funext h1
    rw [if_pos hj]
    show rem (fun x' => N.sent (𝒬.x₁ x') k j src) x = _
    rw [h2, hrem j (F (j + 1)) x, ← h1 x]
    show (N.layer k).message (N.state k ((𝒬.x₁ x).take (j + 1))) src = _
    rw [← hs, List.take_take, min_eq_left hj]
  · rw [if_neg hj, hprev _ (hG p hp _ j.2) (by rw [length_take' _ j.2]; omega)
      (by rw [List.take_take, min_eq_left (by omega), hs])]

/-! ### The construction -/

section Construction
variable {A O X C R : Type} {d : ℕ} {w : Fin 3 → ℕ}

/-- The internal weights `θ₁` write the code `ξ` of the first step and the record coordinates `ρ`, the weights `θ₀`
write nothing. The output matrix alone gives any natural logits `T` on `P`; where the code is present, it gives also
any logits `S` after the removal `rem` at the boundary and at the place of the write; and at the weights `θ₀` every
row of `P` gets one of these two values. -/
structure AcquiresRows [Fintype A] [Fintype O] (𝒬 : RowPrefixes A X C) (ξ : X → ℝ) (ρ : R → X → ℝ)
    (rem : (X → ℝ) → X → ℝ) (P : Finset (List A)) (ε : ℝ) (θ₀ θ₁ : Theta A O d 3 w) : Prop where
  code : ∃ (a : ℝ) (i : Fin (d + 1)) (κ : R → Fin (d + 1)), 0 < a ∧ ∀ (U : O → Fin (d + 1) → ℝ) x,
    (transformer ε (withOutput θ₁ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) i = a * ξ x ∧
      (transformer ε (withOutput θ₀ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) i = 0 ∧
      ∀ j, (transformer ε (withOutput θ₁ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) (κ j) = a * ρ j x
  table : ∀ T S : List A → O → ℝ, ∃ U,
    (∀ p ∈ P, (transformer ε (withOutput θ₁ U)).response p = T p) ∧
    (∀ p : X × C, (transformer ε (withOutput θ₁ U)).responseCut 𝒬.m
      (fun k j i => rem (fun x => (transformer ε (withOutput θ₁ U)).sent (𝒬.x₁ x) k j i) p.1) (𝒬.x₂ p) =
        if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p)) ∧
    (∀ p : X × C, (transformer ε (withOutput θ₁ U)).readout ((transformer ε (withOutput θ₁ U)).stateEarly 1 𝒬.m
      (fun i => (transformer ε (withOutput θ₁ U)).state 1 (𝒬.x₁ p.1) i +
        rem (fun x => (transformer ε (withOutput θ₁ U)).state 2 (𝒬.x₁ x) i -
          (transformer ε (withOutput θ₁ U)).state 1 (𝒬.x₁ x) i) p.1)
      (transformer ε (withOutput θ₁ U)).depth (𝒬.x₂ p)) =
        if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p)) ∧
    ∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p ∨
      (transformer ε (withOutput θ₀ U)).response p = S p

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty (U × V)]

/-- The same for the code of a rectangular table and the removal of its component. -/
structure Acquires [Fintype A] [Fintype O] (𝒬 : RectPrefixes A U V C) (ξ : U × V → ℝ) (P : Finset (List A))
    (ε : ℝ) (θ₀ θ₁ : Theta A O d 3 w) : Prop where
  code : ∃ (a : ℝ) (i : Fin (d + 1)), 0 < a ∧ ∀ (U : O → Fin (d + 1) → ℝ) x,
    (transformer ε (withOutput θ₁ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) i = a * ξ x ∧
      (transformer ε (withOutput θ₀ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) i = 0
  table : ∀ T S : List A → O → ℝ, ∃ U,
    (∀ p ∈ P, (transformer ε (withOutput θ₁ U)).response p = T p) ∧
    (∀ p, (transformer ε (withOutput θ₁ U)).responseOff 𝒬 ξ p =
      if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p)) ∧
    (∀ p, (transformer ε (withOutput θ₁ U)).responseEarly 𝒬 ξ 1 p =
      if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p)) ∧
    ∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p ∨
      (transformer ε (withOutput θ₀ U)).response p = S p

/-- The sum over the positions of a quantity that is present only at the prefixes of the length `m`. -/
theorem sum_place {F : List A → ℝ} {m : ℕ} (hm : 0 < m) (hF : ∀ p, p.length ≠ m → F p = 0) (p : List A) :
    ∑ j : Fin p.length, F (p.take (j + 1)) = if m ≤ p.length then F (p.take m) else 0 := by
  by_cases h : m ≤ p.length
  · rw [if_pos h, Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin p.length)]
    · show F (p.take (m - 1 + 1)) = _
      rw [Nat.sub_add_cancel hm]
    · intro j _ hj
      refine hF _ fun h' => hj (Fin.ext ?_)
      rw [length_take' _ j.2] at h'
      show (j : ℕ) = m - 1
      omega
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j _ => hF _ ?_
    rw [length_take' _ j.2]
    have := j.2
    omega

/-- The construction for any table of rows, any code `ξ` with record coordinates `ρ` that vanish together with it,
and any removal that keeps the functions of one position and annihilates the multiples of the code. -/
theorem exists_acquire_rows [Fintype A] [DecidableEq A] [Fintype O] [Fintype X] [Fintype R] [Nonempty C]
    (𝒬 : RowPrefixes A X C) (ξ : X → ℝ) (ρ : R → X → ℝ) (hρ : ∀ x, ξ x = 0 → ∀ i, ρ i x = 0)
    (rem : (X → ℝ) → X → ℝ)
    (hrem : ∀ (j : ℕ) (g : Option A → ℝ) x, rem (fun x => g (𝒬.x₁ x)[j]?) x = g (𝒬.x₁ x)[j]?)
    (hcode : ∀ a x, rem (fun x => a * ξ x) x = 0) (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible 𝒬.bos p)
    (h2 : ∀ p, 𝒬.x₂ p ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 3 → ℕ) (θ₀ θ₁ : Theta A O d 3 w), AcquiresRows 𝒬 ξ ρ rem P ε θ₀ θ₁ := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = allPrefixes P := ⟨_, rfl⟩
  have hGt : ∀ p ∈ G, ∀ j < p.length, p.take (j + 1) ∈ G := fun p hp j hj => by
    rw [hG] at hp ⊢
    obtain ⟨⟨q, hq, hpq⟩, -⟩ := mem_allPrefixes.1 hp
    refine mem_allPrefixes.2 ⟨⟨q, hq, (List.take_prefix _ _).trans hpq⟩, fun h => ?_⟩
    have := length_take' p hj
    rw [h] at this
    simp at this
  have hGn : ∀ p ∈ G, p ≠ [] := fun p hp => (mem_allPrefixes.1 (hG ▸ hp)).2
  have hGa : ∀ p ∈ G, Admissible 𝒬.bos p := fun p hp => by
    obtain ⟨⟨q, hq, hpq⟩, hne⟩ := mem_allPrefixes.1 (hG ▸ hp)
    exact (hP q hq).of_prefix hpq hne
  have hGl : ∀ p ∈ G, 1 ≤ p.length := fun p hp => List.length_pos_iff.2 (hGn p hp)
  have hGP : ∀ p ∈ P, p ∈ G := fun p hp => by
    rw [hG]
    refine mem_allPrefixes.2 ⟨⟨p, hp, List.prefix_rfl⟩, fun h => ?_⟩
    obtain ⟨q, hq, -⟩ := hP p hp
    rw [h] at hq
    simp at hq
  have hm0 := 𝒬.m_pos
  have hx₁n : ∀ x, 𝒬.x₁ x ≠ [] := fun x h => by
    have := 𝒬.len x
    rw [h] at this
    simp at this
    omega
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hG1 : ∀ x, 𝒬.x₁ x ∈ G := fun x => by
    rw [hG]
    exact mem_allPrefixes.2 ⟨⟨_, h2 (x, c₀), List.prefix_append _ _⟩, hx₁n x⟩
  have hG2 : ∀ p, 𝒬.x₂ p ∈ G := fun p => hGP _ (h2 p)
  have hx₁i : Function.Injective 𝒬.x₁ := fun x x' h => congrArg Prod.fst
    (𝒬.inj (a₁ := (x, c₀)) (a₂ := (x', c₀)) (by show 𝒬.x₁ x ++ _ = 𝒬.x₁ x' ++ _; rw [h]))
  have hx₂l : ∀ p, 𝒬.m < (𝒬.x₂ p).length := fun p => by
    show _ < (𝒬.x₁ p.1 ++ 𝒬.t p.2).length
    rw [List.length_append, 𝒬.len]
    have := List.length_pos_iff.2 (𝒬.t_ne p.2)
    omega
  have hx₂t : ∀ p, (𝒬.x₂ p).take 𝒬.m = 𝒬.x₁ p.1 := fun p => List.take_left' (𝒬.len _)
  -- a quantity that is present only at the lower prefixes
  obtain ⟨pick, hpick⟩ : ∃ pick : (X → ℝ) → List A → ℝ, pick = fun F p =>
    ∑ x, if p = 𝒬.x₁ x then F x else 0 := ⟨_, rfl⟩
  have pick1 : ∀ F x, pick F (𝒬.x₁ x) = F x := fun F x => by
    rw [hpick]
    show ∑ x', (if 𝒬.x₁ x = 𝒬.x₁ x' then F x' else 0) = F x
    simp only [hx₁i.eq_iff]
    rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]
  have pick0 : ∀ F p, (∀ x, p ≠ 𝒬.x₁ x) → pick F p = 0 := fun F p h => by
    rw [hpick]
    exact Finset.sum_eq_zero fun x _ => if_neg (h x)
  have pickl : ∀ F p, p.length ≠ 𝒬.m → pick F p = 0 := fun F p h =>
    pick0 F p fun x e => h (by rw [e, 𝒬.len])
  obtain ⟨h, hh⟩ : ∃ h, h = pick ξ := ⟨_, rfl⟩
  obtain ⟨hh', hhh⟩ : ∃ hh' : List A → ℝ, hh' = fun p => if 𝒬.m ≤ p.length then h (p.take 𝒬.m) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ G, p.length ≤ M := ⟨G.sup List.length, fun p hp => Finset.le_sup hp⟩
  haveI : Fintype {p // p ∈ G ∧ hh' p ≠ 0} :=
    Fintype.subtype (G.filter fun p => hh' p ≠ 0) fun p => Finset.mem_filter
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty ((({p // p ∈ G} ⊕ {p // p ∈ G ∧ hh' p ≠ 0}) ⊕ R) ≃ Fin N) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  -- the record coordinates
  obtain ⟨E, hEd⟩ : ∃ E : List A → Fin (N + 7 + 1) → ℝ, E = fun p =>
    ∑ i : R, Pi.single (hot (e (.inr i))) (pick (ρ i) p) := ⟨_, rfl⟩
  have hEapp : ∀ p j, E p j = ∑ i : R, if j = hot (e (.inr i)) then pick (ρ i) p else 0 := fun p j => by
    rw [hEd]
    show (∑ i : R, (Pi.single (hot (e (.inr i))) (pick (ρ i) p) : Fin (N + 7 + 1) → ℝ)) j = _
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Pi.single_apply _ _ _
  have hEco : ∀ p i, E p (co i) = 0 := fun p i => by
    rw [hEapp]
    exact Finset.sum_eq_zero fun k _ => if_neg (co_ne_hot _ _)
  have hEl : ∀ p k, E p (hot (e (.inl k))) = 0 := fun p k => by
    rw [hEapp]
    exact Finset.sum_eq_zero fun i _ => if_neg fun h => absurd (e.injective (hot_inj.1 h)) Sum.inl_ne_inr
  have hEr : ∀ p i, E p (hot (e (.inr i))) = pick (ρ i) p := fun p i => by
    rw [hEapp, Finset.sum_eq_single i (fun k _ hk => if_neg fun h =>
      hk (Sum.inr.inj (e.injective (hot_inj.1 h))).symm) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hρp : ∀ p, h p = 0 → ∀ i, pick (ρ i) p = 0 := fun p hp i => by
    by_cases hx : ∃ x, p = 𝒬.x₁ x
    · obtain ⟨x, rfl⟩ := hx
      rw [hh, pick1] at hp
      rw [pick1, hρ x hp]
    · exact pick0 _ _ fun x hx' => hx ⟨x, hx'⟩
  have hE0 : ∀ p, h p = 0 → E p = 0 := fun p hp => funext fun j => by
    show E p j = 0
    rw [hEapp]
    exact Finset.sum_eq_zero fun i _ => by rw [hρp p hp i, ite_self]
  obtain ⟨κ, v, c, hκ, hv0, hv1, hvinj⟩ := exists_codes (N := N) 𝒬.bos M hε
  have hd : 0 < N + 7 := by omega
  -- the first block
  obtain ⟨p0, -, hm0', hs0⟩ := block_fit hd (K := Fin M × A)
    (fun q => (codeState 𝒬.bos (some q.2) (κ / ((q.1.val + 1 : ℕ) : ℝ)) 0 0 0 0 : Fin (N + 7 + 1) → ℝ))
    (by
      rintro ⟨i, a⟩ ⟨i', a'⟩ h
      have h2 := congrFun h (co 2)
      have h3 := congrFun h (co 3)
      simp only [codeState_co] at h2 h3
      have h2' : (tokenNum a : ℝ) = tokenNum a' := h2
      have h3' : κ / ((i.val + 1 : ℕ) : ℝ) = κ / ((i'.val + 1 : ℕ) : ℝ) := h3
      have h4 := (Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective (R := ℝ) h2'))
      have h5 : ((i.val + 1 : ℕ) : ℝ) = ((i'.val + 1 : ℕ) : ℝ) := by
        rw [div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
          (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))] at h3'
        exact (mul_left_cancel₀ hκ.ne' h3').symm
      have h6 : i = i' := Fin.ext (Nat.succ_injective (Nat.cast_injective (R := ℝ) h5))
      rw [h4, h6])
    (co 0) (co 1) (co 3) (fun q => codeState_co ..)
    (fun q => Pi.single (co 4) (c (q.1.val + 1) (some q.2))) hε
  -- the mean code of a prefix, the write and its balance
  obtain ⟨b, hb⟩ : ∃ b : List A → ℝ, b = fun p => (p.length : ℝ)⁻¹ *
    ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : List A → ℝ → ℝ → Fin (N + 7 + 1) → ℝ, z = fun p x m =>
    codeState 𝒬.bos p.getLast? (κ / p.length) (c p.length p.getLast?) (b p) x m := ⟨_, rfl⟩
  have hzhot : ∀ p x m i, z p x m (hot i) = 0 := fun p x m i => by
    rw [hz]
    exact st_hot _ i
  have hEsq : ∀ p x m, ∑ j, (z p x m + E p) j ^ 2 = ∑ j, z p x m j ^ 2 + ∑ i, pick (ρ i) p ^ 2 := fun p x m => by
    have h1 : ∑ i, pick (ρ i) p ^ 2 = ∑ j, E p j ^ 2 := by
      refine Fintype.sum_of_injective (fun i : R => (hot (e (.inr i)) : Fin (N + 7 + 1)))
        (fun i i' h => Sum.inr.inj (e.injective (hot_inj.1 h))) _ _ (fun j hj => ?_) fun i => ?_
      · have h0 : E p j = 0 := by
          rw [hEapp]
          exact Finset.sum_eq_zero fun i _ => if_neg fun h => hj ⟨i, h.symm⟩
        rw [h0, zero_pow two_ne_zero]
      · show pick (ρ i) p ^ 2 = E p (hot (e (.inr i))) ^ 2
        rw [hEr]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : z p x m j * E p j = 0 := by
      rw [hEapp, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hj : j = hot (e (.inr i))
      · rw [hj, hzhot, zero_mul]
      · rw [if_neg hj, mul_zero]
    rw [Pi.add_apply, add_sq, mul_assoc, h0, mul_zero, add_zero]
  obtain ⟨Q, hQ⟩ : ∃ Q : X → ℝ, Q = fun x => ∑ j, z (𝒬.x₁ x) 0 0 j ^ 2 + ξ x ^ 2 + ∑ i, ρ i x ^ 2 := ⟨_, rfl⟩
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => by
    rw [hQ]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ x, Q x := ⟨_, rfl⟩
  have hQB : ∀ x, Q x ≤ B := fun x => by
    rw [hB]
    exact Finset.single_le_sum (fun x _ => hQ0 x) (Finset.mem_univ x)
  have hB0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun x _ => hQ0 x
  obtain ⟨g, hg⟩ : ∃ g, g = pick fun x => if ξ x = 0 then 0 else Real.sqrt (B - Q x) := ⟨_, rfl⟩
  have hg0 : ∀ p, h p = 0 → g p = 0 := fun p hp => by
    by_cases hx : ∃ x, p = 𝒬.x₁ x
    · obtain ⟨x, rfl⟩ := hx
      rw [hh, pick1] at hp
      rw [hg, pick1, if_pos hp]
    · rw [hg]
      exact pick0 _ _ fun x hx' => hx ⟨x, hx'⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (Real.sqrt (B / ((N + 7 + 1 : ℕ) : ℝ) + ε))⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (div_nonneg hB0 (Nat.cast_nonneg _)) hε))
  have hzero : ∀ p m, rmsNorm ε 1 0 (z p 0 m) (co 6) = 0 := fun p m => by
    rw [rms_one_apply, hz]
    show (codeState _ _ _ _ _ _ _ : Fin (N + 7 + 1) → ℝ) (co 6) / _ = 0
    rw [codeState_co]
    exact zero_div _
  have hmsg : ∀ p, rmsNorm ε 1 0 (z p (h p) (g p) + E p) (co 6) = a * h p ∧
      ∀ i, rmsNorm ε 1 0 (z p (h p) (g p) + E p) (hot (e (.inr i))) = a * pick (ρ i) p := by
    intro p
    by_cases hp : h p = 0
    · rw [hE0 p hp, add_zero, hp]
      refine ⟨by rw [hzero, mul_zero], fun i => ?_⟩
      rw [rms_one_apply, hzhot, zero_div, hρp p hp i, mul_zero]
    · obtain ⟨x, rfl⟩ : ∃ x, p = 𝒬.x₁ x := by
        refine Classical.byContradiction fun hno => hp ?_
        have h0 : ∀ x, p ≠ 𝒬.x₁ x := fun x h' => hno ⟨x, h'⟩
        rw [hh]
        exact pick0 _ _ h0
      have h3 : h (𝒬.x₁ x) = ξ x := by rw [hh, pick1]
      rw [h3] at hp
      have h4 : g (𝒬.x₁ x) = Real.sqrt (B - Q x) := by rw [hg, pick1, if_neg hp]
      have h5 : ∑ j, (z (𝒬.x₁ x) (h (𝒬.x₁ x)) (g (𝒬.x₁ x)) + E (𝒬.x₁ x)) j ^ 2 = B := by
        have h6 : ∑ j, z (𝒬.x₁ x) (h (𝒬.x₁ x)) (g (𝒬.x₁ x)) j ^ 2 =
            ∑ j, z (𝒬.x₁ x) 0 0 j ^ 2 + (h (𝒬.x₁ x) ^ 2 + g (𝒬.x₁ x) ^ 2) := by
          rw [hz]
          exact codeState_sq ..
        have h7 : Q x = ∑ j, z (𝒬.x₁ x) 0 0 j ^ 2 + ξ x ^ 2 + ∑ i, ρ i x ^ 2 := by rw [hQ]
        have h9 : ∑ i, pick (ρ i) (𝒬.x₁ x) ^ 2 = ∑ i, ρ i x ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [pick1]
        rw [hEsq, h6, h4, h3, h9, Real.sq_sqrt (sub_nonneg.2 (hQB x))]
        linarith
      have h8 : z (𝒬.x₁ x) (h (𝒬.x₁ x)) (g (𝒬.x₁ x)) (co 6) = h (𝒬.x₁ x) := by
        rw [hz]
        exact codeState_co ..
      refine ⟨?_, fun i => ?_⟩
      · rw [rms_one_apply, h5, ha, Pi.add_apply, hEco, add_zero, h8, div_eq_inv_mul]
      · rw [rms_one_apply, h5, ha, Pi.add_apply, hzhot, zero_add, hEr, div_eq_inv_mul]
  have hzinj : ∀ p ∈ G, ∀ q ∈ G, ∀ x x' m m' (E₁ E₂ : Fin (N + 7 + 1) → ℝ), (∀ i, E₁ (co i) = 0) →
      (∀ i, E₂ (co i) = 0) → z p x m + E₁ = z q x' m' + E₂ → p = q ∧ x = x' ∧ m = m' := by
    intro p hp q hq x x' m m' E₁ E₂ hE₁ hE₂ he
    rw [hz] at he
    have h3 := congrFun he (co 3)
    have h5 := congrFun he (co 5)
    have h6 := congrFun he (co 6)
    have h7 := congrFun he (co 7)
    simp only [Pi.add_apply, hE₁, hE₂, add_zero, codeState_co] at h3 h5 h6 h7
    have h3' : κ / (p.length : ℝ) = κ / (q.length : ℝ) := h3
    have h5' : b p = b q := h5
    have hp0 : (p.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hGl p hp))
    have hq0 : (q.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hGl q hq))
    have hl : p.length = q.length := by
      rw [div_eq_div_iff hp0 hq0] at h3'
      exact (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hκ.ne' h3')).symm
    refine ⟨hvinj p q hl ?_, h6, h7⟩
    rw [hb] at h5'
    have h5'' : (p.length : ℝ)⁻¹ * ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? =
      (q.length : ℝ)⁻¹ * ∑ j : Fin q.length, v (j + 1) q[(j : ℕ)]? := h5'
    rw [show (q.length : ℝ) = p.length by rw [hl]] at h5''
    exact mul_left_cancel₀ (inv_ne_zero hp0) h5''
  -- the second block
  obtain ⟨p1, -, hm1, hs1, hs1'⟩ := block_fit_full hd (K := {p // p ∈ G}) (fun p => z p.1 0 0)
    (fun p q he => Subtype.ext (hzinj p.1 p.2 q.1 q.2 0 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl)
      (congrArg (· + 0) he)).1)
    (co 0) (co 4) (co 5) (fun q => by rw [hz]; exact codeState_co ..)
    (fun p => Pi.single (co 6) (h p.1) + Pi.single (co 7) (g p.1) + E p.1) hε
  -- the third block
  obtain ⟨μ, hμ⟩ : ∃ μ : List A → ℝ, μ = fun p => (p.length : ℝ)⁻¹ * (a * hh' p) := ⟨_, rfl⟩
  have hsumh : ∀ p : List A, ∑ j : Fin p.length, a * h (p.take (j + 1)) = a * hh' p := by
    intro p
    refine (sum_place (F := fun p => a * h p) hm0 (fun p hp => ?_) p).trans ?_
    · show a * h p = 0
      rw [hh, pickl _ _ hp, mul_zero]
    · rw [hhh]
      show (if 𝒬.m ≤ p.length then a * h (p.take 𝒬.m) else 0) =
        a * (if 𝒬.m ≤ p.length then h (p.take 𝒬.m) else 0)
      split_ifs
      · rfl
      · rw [mul_zero]
  have hμ0 : ∀ p ∈ G, hh' p ≠ 0 → μ p ≠ 0 := fun p hp h0 => by
    rw [hμ]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hGl p hp))))
      (mul_ne_zero ha0.ne' h0)
  have hμz : ∀ p, hh' p = 0 → μ p = 0 := fun p h0 => by
    rw [hμ]
    show _ * (a * hh' p) = 0
    rw [h0, mul_zero, mul_zero]
  have hhz : ∀ p, hh' p = 0 → h p = 0 := fun p h0 => by
    by_cases hp : p.length = 𝒬.m
    · rw [hhh] at h0
      have h1 : (if 𝒬.m ≤ p.length then h (p.take 𝒬.m) else 0) = 0 := h0
      rwa [if_pos hp.ge, ← hp, List.take_length] at h1
    · rw [hh]
      exact pickl _ _ hp
  obtain ⟨φ, hφ⟩ : ∃ φ : ({p // p ∈ G} ⊕ {p // p ∈ G ∧ hh' p ≠ 0}) → Fin (N + 7 + 1) → ℝ, φ =
    Sum.elim (fun p => z p.1 (h p.1) (g p.1 + μ p.1) + E p.1) (fun p => z p.1 0 0) := ⟨_, rfl⟩
  have hφinj : Function.Injective φ := by
    have key : ∀ (p : {p // p ∈ G}) (q : {p // p ∈ G ∧ hh' p ≠ 0}),
        z p.1 (h p.1) (g p.1 + μ p.1) + E p.1 ≠ z q.1 0 0 := by
      intro p q he
      obtain ⟨h1, h2, h3⟩ := hzinj _ p.2 _ q.2.1 _ _ _ _ (E p.1) 0 (hEco _) (fun _ => rfl)
        (he.trans (add_zero _).symm)
      rw [hg0 _ h2, zero_add] at h3
      exact hμ0 _ p.2 (by rw [h1]; exact q.2.2) h3
    rw [hφ]
    rintro (p | p) (q | q) he
    · exact congrArg Sum.inl (Subtype.ext (hzinj _ p.2 _ q.2 _ _ _ _ (E p.1) (E q.1) (hEco _) (hEco _) he).1)
    · exact absurd he (key p q)
    · exact absurd he.symm (key q p)
    · exact congrArg Sum.inr (Subtype.ext (hzinj p.1 p.2.1 q.1 q.2.1 0 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl)
        (congrArg (· + 0) he)).1)
  have hφhot : ∀ k i, φ k (hot (e (.inl i))) = 0 := by
    rintro (p | s) i
    · rw [hφ]
      show (z p.1 (h p.1) (g p.1 + μ p.1) + E p.1) (hot (e (.inl i))) = 0
      rw [Pi.add_apply, hzhot, hEl, add_zero]
    · rw [hφ]
      exact hzhot _ _ _ _
  have hφ0 : ∀ k, φ k (co 0) = 1 := by
    rintro (p | s)
    · rw [hφ]
      show (z p.1 (h p.1) (g p.1 + μ p.1) + E p.1) (co 0) = 1
      rw [Pi.add_apply, hEco, add_zero, hz]
      exact codeState_co ..
    · rw [hφ, hz]
      exact codeState_co ..
  have hfex : ∀ k, ∃ f, rmsNorm ε 1 0 (φ k + Pi.single (hot (e (.inl k))) f) (hot (e (.inl k))) = 1 / 2 := fun k =>
    exists_write hε (φ k) (hot (e (.inl k))) (hφhot k _) (by rw [abs_of_nonneg] <;> norm_num)
  choose f hf using hfex
  obtain ⟨p2, -, hm2, hs2⟩ := block_fit hd (K := {p // p ∈ G} ⊕ {p // p ∈ G ∧ hh' p ≠ 0}) φ hφinj
    (co 0) (co 6) (co 7) hφ0 (fun k => Pi.single (hot (e (.inl k))) (f k)) hε
  -- the state that has received no code
  have hsil : ∀ p (hp : p ∈ G), ∃ k, z p 0 0 = φ k ∧ ∀ (T S : List A → O → ℝ),
      Sum.elim (fun p : {p // p ∈ G} => T p.1) (fun p : {p // p ∈ G ∧ hh' p ≠ 0} => S p.1) k =
        if hh' p = 0 then T p else S p := by
    intro p hp
    by_cases h0 : hh' p = 0
    · refine ⟨.inl ⟨p, hp⟩, ?_, fun T S => (if_pos h0).symm⟩
      rw [hφ]
      show z p 0 0 = z p (h p) (g p + μ p) + E p
      rw [hE0 p (hhz p h0), hhz p h0, hg0 p (hhz p h0), hμz p h0, add_zero, add_zero]
    · refine ⟨.inr ⟨p, hp, h0⟩, ?_, fun T S => (if_neg h0).symm⟩
      rw [hφ]
      rfl
  -- the parameters
  obtain ⟨bl, hbl⟩ : ∃ bl : Fin 3 → Σ w, (BlockSlot (N + 7) w → ℝ), bl = ![⟨_, p0⟩, ⟨_, p1⟩, ⟨_, p2⟩] :=
    ⟨_, rfl⟩
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁ : Theta A O (N + 7) 3 (fun l => (bl l).1), θ₁ =
    mkTheta (fun a => codeState 𝒬.bos (some a) 0 0 0 0 0) bl := ⟨_, rfl⟩
  -- the first two states of both networks
  have hX : ∀ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O,
      (∀ a, W.embed a = codeState 𝒬.bos (some a) 0 0 0 0 0) → W.layer 0 = blockLayer ε p0 →
      (∀ q ∈ G, (W.layer 0).message (W.state 0 q) (co 1) = if q.getLast? = some 𝒬.bos then κ else 0) ∧
      (∀ p ∈ G, ∀ Ms : Fin p.length → Fin (N + 7 + 1) → ℝ,
        (∀ j, Ms j (co 1) = (W.layer 0).message (W.state 0 (p.take (j + 1))) (co 1)) →
        (W.layer 0).step (W.state 0 p) p.length Ms = W.state 1 p) ∧
      ∀ p ∈ G, W.state 1 p = codeState 𝒬.bos p.getLast? (κ / p.length) (c p.length p.getLast?) 0 0 0 := by
    intro W hE hL0
    have hX0 : ∀ p ∈ G, W.state 0 p = codeState 𝒬.bos p.getLast? 0 0 0 0 0 := by
      intro p hp
      show (p.getLast?).elim 0 W.embed = _
      cases hl : p.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hl) (hGn p hp)
      | some a => exact hE a
    have hval0 : ∀ q ∈ G, (W.layer 0).message (W.state 0 q) (co 1) =
        if q.getLast? = some 𝒬.bos then κ else 0 := by
      intro q hq
      rw [hL0, hm0', hX0 q hq, hv0]
    have hstep0 : ∀ p ∈ G, ∀ Ms : Fin p.length → Fin (N + 7 + 1) → ℝ,
        (∀ j, Ms j (co 1) = (W.layer 0).message (W.state 0 (p.take (j + 1))) (co 1)) →
        (W.layer 0).step (W.state 0 p) p.length Ms =
          codeState 𝒬.bos p.getLast? (κ / p.length) (c p.length p.getLast?) 0 0 0 := by
      intro p hp Ms hMs
      have hsum : ∑ j, Ms j (co 1) = κ := by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_bos (hGa p hp) κ)
        rw [hMs, hval0 _ (hGt p hp _ j.2), take_getLast? _ j.2]
      obtain ⟨a, ha⟩ : ∃ a, p.getLast? = some a :=
        Option.ne_none_iff_exists'.1 fun hl => hGn p hp (List.getLast?_eq_none_iff.1 hl)
      have h1 := hGl p hp
      have h2 := hM p hp
      have h3 : p.length - 1 + 1 = p.length := by omega
      rw [hX0 p hp, hL0]
      refine (hs0 _ _ Ms (⟨p.length - 1, by omega⟩, a) ?_).trans ?_
      · show codeState _ (some a) (κ / ((p.length - 1 + 1 : ℕ) : ℝ)) 0 0 0 0 = _
        rw [hsum, codeState_three, h3, ha, div_eq_inv_mul]
      · show codeState _ (some a) (κ / ((p.length - 1 + 1 : ℕ) : ℝ)) 0 0 0 0 +
          Pi.single (co 4) (c (p.length - 1 + 1) (some a)) = _
        rw [codeState_four, h3, ha]
    have hX1 : ∀ p ∈ G, W.state 1 p =
        codeState 𝒬.bos p.getLast? (κ / p.length) (c p.length p.getLast?) 0 0 0 := fun p hp =>
      hstep0 p hp _ fun j => rfl
    exact ⟨hval0, fun p hp Ms hMs => (hstep0 p hp Ms hMs).trans (hX1 p hp).symm, hX1⟩
  have hsum1 : ∀ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O,
      (∀ q ∈ G, (W.layer 1).message (W.state 1 q) (co 4) = v q.length q.getLast?) → ∀ p ∈ G,
      ∀ Ms : Fin p.length → Fin (N + 7 + 1) → ℝ,
        (∀ j, Ms j (co 4) = (W.layer 1).message (W.state 1 (p.take (j + 1))) (co 4)) →
        ∑ j, Ms j (co 4) = ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? := by
    intro W hval1 p hp Ms hMs
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMs, hval1 _ (hGt p hp _ j.2), take_getLast? _ j.2, length_take' _ j.2]
  have hz5 : ∀ p : List A, (codeState 𝒬.bos p.getLast? (κ / p.length) (c p.length p.getLast?) 0 0 0 +
      Pi.single (co 5) ((p.length : ℝ)⁻¹ * ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]?) :
        Fin (N + 7 + 1) → ℝ) = z p 0 0 := by
    intro p
    rw [codeState_five, hz, hb]
  have hz6 : ∀ p : List A, z p 0 0 + (Pi.single (co 6) (h p) + Pi.single (co 7) (g p) + E p) =
      z p (h p) (g p) + E p := by
    intro p
    rw [← add_assoc]
    refine congrArg (· + E p) ?_
    rw [hz, ← add_assoc]
    show codeState _ _ _ _ _ 0 0 + _ + _ = codeState _ _ _ _ _ _ _
    rw [codeState_six, codeState_seven]
  have hz7 : ∀ p x, z p 0 x = z p 0 0 + Pi.single (co 7) x := by
    intro p x
    rw [hz]
    exact (codeState_seven ..).symm
  -- the third block at a state without the code
  have hstep2 : ∀ p (hp : p ∈ G) (Ms : Fin p.length → Fin (N + 7 + 1) → ℝ), ∑ j, Ms j (co 6) = 0 →
      ∀ k, z p 0 0 = φ k → (blockLayer ε p2).step (z p 0 0) p.length Ms =
        φ k + Pi.single (hot (e (.inl k))) (f k) := by
    intro p hp Ms hMs k hk
    refine hs2 _ _ _ k ?_
    rw [hMs, mul_zero, Pi.single_zero, add_zero, hk]
  refine ⟨N + 7, fun l => (bl l).1, dropWrite 1 θ₁, θ₁,
    ⟨a, co 6, fun i => hot (e (.inr i)), ha0, fun Um x => ?_⟩, fun T S => ?_⟩
  -- the code
  · have hj : 𝒬.m - 1 + 1 = 𝒬.m := Nat.sub_add_cancel hm0
    have ht : (𝒬.x₁ x).take (𝒬.m - 1 + 1) = 𝒬.x₁ x := by rw [hj, ← 𝒬.len x, List.take_length]
    have key : (transformer ε (withOutput θ₁ Um)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) (co 6) = a * ξ x ∧
        ∀ i, (transformer ε (withOutput θ₁ Um)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) (hot (e (.inr i))) = a * ρ i x := by
      obtain ⟨W, hW⟩ : ∃ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O, W =
        transformer ε (withOutput θ₁ Um) := ⟨_, rfl⟩
      have hL0 : W.layer 0 = blockLayer ε p0 := by rw [hW, hθ₁, hbl]; rfl
      have hL1 : W.layer 1 = blockLayer ε p1 := by rw [hW, hθ₁, hbl]; rfl
      have hL2 : W.layer 2 = blockLayer ε p2 := by rw [hW, hθ₁, hbl]; rfl
      obtain ⟨-, -, hX1⟩ := hX W (fun a => by rw [hW, hθ₁]; rfl) hL0
      have hval1 : ∀ q ∈ G, (W.layer 1).message (W.state 1 q) (co 4) = v q.length q.getLast? := fun q hq => by
        rw [hL1, hm1, hX1 q hq, hv1 _ _ (hGl q hq) (hM q hq)]
      have hX2 : W.state 2 (𝒬.x₁ x) = z (𝒬.x₁ x) (h (𝒬.x₁ x)) (g (𝒬.x₁ x)) + E (𝒬.x₁ x) := by
        have h1 := hsum1 W hval1 _ (hG1 x) (fun j => (W.layer 1).message (W.state 1 ((𝒬.x₁ x).take (j + 1))))
          fun j => rfl
        show (W.layer 1).step (W.state 1 (𝒬.x₁ x)) _ _ = _
        rw [hX1 _ (hG1 x)]
        rw [hL1] at h1 ⊢
        exact (hs1 _ _ _ ⟨_, hG1 x⟩ (by rw [h1, hz5])).trans (hz6 _)
      have hs : W.sent (𝒬.x₁ x) 2 (𝒬.m - 1) =
          rmsNorm ε 1 0 (z (𝒬.x₁ x) (h (𝒬.x₁ x)) (g (𝒬.x₁ x)) + E (𝒬.x₁ x)) := by
        rw [CausalNet.sent, ht, hX2, hL2, hm2]
      rw [← hW, hs]
      exact ⟨by rw [(hmsg _).1, hh, pick1], fun i => by rw [(hmsg _).2, pick1]⟩
    refine ⟨key.1, ?_, key.2⟩
    · obtain ⟨W, hW⟩ : ∃ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O, W =
        transformer ε (withOutput (dropWrite 1 θ₁) Um) := ⟨_, rfl⟩
      have hL0 : W.layer 0 = blockLayer ε p0 := by rw [hW, hθ₁, hbl]; rfl
      have hL1 : W.layer 1 = blockLayer ε (noDown p1) := by rw [hW, hθ₁, hbl]; rfl
      have hL2 : W.layer 2 = blockLayer ε p2 := by rw [hW, hθ₁, hbl]; rfl
      obtain ⟨-, -, hX1⟩ := hX W (fun a => by rw [hW, hθ₁]; rfl) hL0
      have hval1 : ∀ q ∈ G, (W.layer 1).message (W.state 1 q) (co 4) = v q.length q.getLast? := fun q hq => by
        rw [hL1]
        show (blockLayer ε p1).message _ _ = _
        rw [hm1, hX1 q hq, hv1 _ _ (hGl q hq) (hM q hq)]
      have hX2 : W.state 2 (𝒬.x₁ x) = z (𝒬.x₁ x) 0 0 := by
        have h1 := hsum1 W hval1 _ (hG1 x) (fun j => (W.layer 1).message (W.state 1 ((𝒬.x₁ x).take (j + 1))))
          fun j => rfl
        show (W.layer 1).step (W.state 1 (𝒬.x₁ x)) _ _ = _
        rw [hX1 _ (hG1 x)]
        rw [hL1] at h1 ⊢
        rw [hs1', h1, hz5]
      rw [← hW, CausalNet.sent, ht, hX2, hL2, hm2, hzero]
  -- the tables
  obtain ⟨Tab, hTab⟩ : ∃ Tab : ({p // p ∈ G} ⊕ {p // p ∈ G ∧ hh' p ≠ 0}) → O → ℝ, Tab =
    Sum.elim (fun p => T p.1) (fun p => S p.1) := ⟨_, rfl⟩
  obtain ⟨Um, hUm⟩ : ∃ Um : O → Fin (N + 7 + 1) → ℝ, Um = fun o j =>
    ∑ i : {p // p ∈ G} ⊕ {p // p ∈ G ∧ hh' p ≠ 0}, if j = hot (e (.inl i)) then 2 * Tab i o else 0 := ⟨_, rfl⟩
  have hread : ∀ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O,
      (∀ x o, W.readout x o = ∑ j, Um o j * rmsNorm ε 1 0 x j) →
      ∀ k, W.readout (φ k + Pi.single (hot (e (.inl k))) (f k)) = Tab k := by
    intro W hWr k
    funext o
    have h2 : ∀ i, rmsNorm ε 1 0 (φ k + Pi.single (hot (e (.inl k))) (f k)) (hot (e (.inl i))) =
        if i = k then 1 / 2 else 0 := by
      intro i
      by_cases hi : i = k
      · rw [if_pos hi, hi, hf]
      · rw [if_neg hi, rms_one_apply, Pi.add_apply, hφhot, Pi.single_apply,
          if_neg fun h => hi (Sum.inl.inj (e.injective (hot_inj.1 h))), add_zero, zero_div]
    rw [hWr, hUm]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, h2, mul_ite, mul_zero]
    ring
  have hoff : ∀ p, (hh' (𝒬.x₂ p) = 0) ↔ ξ p.1 = 0 := fun p => by
    have h1 : hh' (𝒬.x₂ p) = ξ p.1 := by
      rw [hhh]
      show (if 𝒬.m ≤ (𝒬.x₂ p).length then h ((𝒬.x₂ p).take 𝒬.m) else 0) = _
      rw [if_pos (hx₂l p).le, hx₂t, hh, pick1]
    rw [h1]
  refine ⟨Um, ?_⟩
  rw [← and_assoc, ← and_assoc]
  constructor
  -- the network that writes the code
  · obtain ⟨W, hW⟩ : ∃ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O, W =
      transformer ε (withOutput θ₁ Um) := ⟨_, rfl⟩
    have hL0 : W.layer 0 = blockLayer ε p0 := by rw [hW, hθ₁, hbl]; rfl
    have hL1 : W.layer 1 = blockLayer ε p1 := by rw [hW, hθ₁, hbl]; rfl
    have hL2 : W.layer 2 = blockLayer ε p2 := by rw [hW, hθ₁, hbl]; rfl
    have hdep : W.depth = 3 := by rw [hW]; rfl
    have hWr := hread W fun x o => by rw [hW, hθ₁]; rfl
    obtain ⟨hval0, hstep0, hX1⟩ := hX W (fun a => by rw [hW, hθ₁]; rfl) hL0
    have hval1 : ∀ q ∈ G, (W.layer 1).message (W.state 1 q) (co 4) = v q.length q.getLast? := fun q hq => by
      rw [hL1, hm1, hX1 q hq, hv1 _ _ (hGl q hq) (hM q hq)]
    have hstep1 : ∀ p ∈ G, ∀ Ms : Fin p.length → Fin (N + 7 + 1) → ℝ,
        (∀ j, Ms j (co 4) = (W.layer 1).message (W.state 1 (p.take (j + 1))) (co 4)) →
        (W.layer 1).step (W.state 1 p) p.length Ms = z p (h p) (g p) + E p := by
      intro p hp Ms hMs
      have h1 := hsum1 W hval1 p hp Ms hMs
      rw [hX1 p hp, hL1]
      exact (hs1 _ _ _ ⟨p, hp⟩ (by rw [h1, hz5])).trans (hz6 p)
    have hX2 : ∀ p ∈ G, W.state 2 p = z p (h p) (g p) + E p := fun p hp => hstep1 p hp _ fun j => rfl
    have hval2 : ∀ q ∈ G, (W.layer 2).message (W.state 2 q) (co 6) = a * h q := fun q hq => by
      rw [hL2, hm2, hX2 q hq, (hmsg q).1]
    have hX3 : ∀ p (hp : p ∈ G), W.state 3 p =
        φ (.inl ⟨p, hp⟩) + Pi.single (hot (e (.inl (.inl ⟨p, hp⟩)))) (f (.inl ⟨p, hp⟩)) := by
      intro p hp
      have hsum : ∑ j : Fin p.length, (W.layer 2).message (W.state 2 (p.take (j + 1))) (co 6) = a * hh' p := by
        rw [← hsumh p]
        exact Finset.sum_congr rfl fun j _ => hval2 _ (hGt p hp _ j.2)
      show (W.layer 2).step (W.state 2 p) p.length _ = _
      rw [hX2 p hp]
      rw [hL2] at hsum ⊢
      refine hs2 _ _ _ (.inl ⟨p, hp⟩) ?_
      rw [hsum, hφ]
      show z p (h p) (g p + μ p) + E p =
        z p (h p) (g p) + E p + Pi.single (co 7) ((p.length : ℝ)⁻¹ * (a * hh' p))
      rw [add_right_comm (z p (h p) (g p))]
      refine congrArg (· + E p) ?_
      rw [hμ, hz]
      show codeState _ _ _ _ _ _ _ = codeState _ _ _ _ _ _ _ + _
      unfold codeState
      rw [st_add]
      refine congrArg st (funext fun i => ?_)
      rw [Pi.add_apply, Pi.single_apply]
      fin_cases i <;> simp
    -- a state of an upper prefix that receives no code
    have hlast : ∀ (p : X × C) (Ms : Fin (𝒬.x₂ p).length → Fin (N + 7 + 1) → ℝ),
        (∀ j, Ms j (co 6) = 0) → W.readout ((W.layer 2).step (W.state 2 (𝒬.x₂ p)) (𝒬.x₂ p).length Ms) =
          if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p) := by
      intro p Ms hMs
      obtain ⟨k, hk, hkT⟩ := hsil _ (hG2 p)
      have h1 : h (𝒬.x₂ p) = 0 := by
        rw [hh]
        exact pickl _ _ (hx₂l p).ne'
      rw [hX2 _ (hG2 p), hE0 _ h1, h1, hg0 _ h1, add_zero, hL2,
        hstep2 _ (hG2 p) Ms (Finset.sum_eq_zero fun j _ => hMs j) k hk, hWr, hTab, hkT]
      simp only [hoff]
    -- the removal at the boundary
    have hO : ∀ p : X × C, W.responseCut 𝒬.m (fun k j i => rem (fun x => W.sent (𝒬.x₁ x) k j i) p.1) (𝒬.x₂ p) =
        if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p) := by
      intro p
      obtain ⟨I, hI⟩ : ∃ I : ℕ → ℕ → Fin (N + 7 + 1) → ℝ, I = fun k j i =>
        rem (fun x => W.sent (𝒬.x₁ x) k j i) p.1 := ⟨_, rfl⟩
      have hR1 : ∀ q ∈ G, 𝒬.m < q.length → q.take 𝒬.m = 𝒬.x₁ p.1 → W.stateCut 𝒬.m I 1 q = W.state 1 q := by
        rw [hI]
        exact cut_eq_nat W 𝒬 hrem (G : Set (List A)) (fun p hp => hGt p hp) hG1 0 (co 1)
          (fun _ o => if o = some 𝒬.bos then κ else 0) hval0 hstep0 p.1 fun q _ _ _ => rfl
      have hR2 : ∀ q ∈ G, 𝒬.m < q.length → q.take 𝒬.m = 𝒬.x₁ p.1 → W.stateCut 𝒬.m I 2 q = W.state 2 q := by
        rw [hI] at hR1 ⊢
        exact cut_eq_nat W 𝒬 hrem (G : Set (List A)) (fun p hp => hGt p hp) hG1 1 (co 4) _ hval1
          (fun q hq Ms hMs => (hstep1 q hq Ms hMs).trans (hX2 q hq).symm) p.1 hR1
      show W.readout (W.stateCut 𝒬.m _ W.depth (𝒬.x₂ p)) = _
      rw [hdep, ← hI]
      have e1 : W.stateCut 𝒬.m I 3 (𝒬.x₂ p) = (W.layer 2).step (W.stateCut 𝒬.m I 2 (𝒬.x₂ p)) (𝒬.x₂ p).length
          fun j => if (j : ℕ) + 1 ≤ 𝒬.m then I 2 j else
            (W.layer 2).message (W.stateCut 𝒬.m I 2 ((𝒬.x₂ p).take (j + 1))) := if_neg (not_le.2 (hx₂l p))
      rw [e1, hR2 _ (hG2 p) (hx₂l p) (hx₂t p)]
      refine hlast p _ fun j => ?_
      by_cases hj : (j : ℕ) + 1 ≤ 𝒬.m
      · rw [if_pos hj, hI]
        have hlj : ∀ x', (j : ℕ) < (𝒬.x₁ x').length := fun x' => by rw [𝒬.len]; exact hj
        have h1 : ∀ x', W.sent (𝒬.x₁ x') 2 j (co 6) = a * h ((𝒬.x₁ x').take (j + 1)) := fun x' =>
          hval2 _ (hGt _ (hG1 x') _ (hlj x'))
        show rem (fun x => W.sent (𝒬.x₁ x) 2 j (co 6)) p.1 = 0
        rcases hj.eq_or_lt with he | hlt
        · have h2 : (fun x => W.sent (𝒬.x₁ x) 2 j (co 6)) = fun x => a * ξ x := funext fun x => by
            rw [h1, he, ← 𝒬.len x, List.take_length, hh, pick1]
          rw [h2]
          exact hcode a p.1
        · have h2 : (fun x => W.sent (𝒬.x₁ x) 2 j (co 6)) = fun x => 0 * ξ x := funext fun x => by
            rw [h1, hh, pickl _ _ (by rw [length_take' _ (hlj x)]; omega), mul_zero, zero_mul]
          rw [h2]
          exact hcode 0 p.1
      · have hlen := length_take' (𝒬.x₂ p) j.2
        rw [if_neg hj, hR2 _ (hGt _ (hG2 p) _ j.2) (by rw [hlen]; omega)
          (by rw [List.take_take, min_eq_left (by omega), hx₂t]), hval2 _ (hGt _ (hG2 p) _ j.2), hh,
          pickl _ _ (by rw [hlen]; omega), mul_zero]
    -- the removal at the place of the write
    have hE : ∀ p : X × C, W.readout (W.stateEarly 1 𝒬.m (fun i => W.state 1 (𝒬.x₁ p.1) i +
        rem (fun x => W.state 2 (𝒬.x₁ x) i - W.state 1 (𝒬.x₁ x) i) p.1) W.depth (𝒬.x₂ p)) =
        if ξ p.1 = 0 then T (𝒬.x₂ p) else S (𝒬.x₂ p) := by
      intro p
      obtain ⟨Z, hZ⟩ : ∃ Z : Fin (N + 7 + 1) → ℝ, Z = fun i => W.state 1 (𝒬.x₁ p.1) i +
        rem (fun x => W.state 2 (𝒬.x₁ x) i - W.state 1 (𝒬.x₁ x) i) p.1 := ⟨_, rfl⟩
      have hZ6 : Z (co 6) = 0 := by
        have h1 : ∀ x, W.state 1 (𝒬.x₁ x) (co 6) = 0 := fun x => by
          rw [hX1 _ (hG1 x)]
          exact codeState_co ..
        have h2 : ∀ x, W.state 2 (𝒬.x₁ x) (co 6) = ξ x := fun x => by
          rw [hX2 _ (hG1 x), Pi.add_apply, hEco, add_zero, hz]
          refine (codeState_co ..).trans ?_
          show h (𝒬.x₁ x) = ξ x
          rw [hh, pick1]
        rw [hZ]
        show W.state 1 (𝒬.x₁ p.1) (co 6) +
          rem (fun x => W.state 2 (𝒬.x₁ x) (co 6) - W.state 1 (𝒬.x₁ x) (co 6)) p.1 = 0
        have h3 : (fun x => W.state 2 (𝒬.x₁ x) (co 6) - W.state 1 (𝒬.x₁ x) (co 6)) = fun x => 1 * ξ x :=
          funext fun x => by rw [h1, h2, sub_zero, one_mul]
        rw [h1, zero_add, h3]
        exact hcode 1 p.1
      rw [hdep, ← hZ, W.stateEarly_later (by norm_num : 1 < 2) Z (hx₂l p),
        W.stateEarly_other Z (hx₂l p).ne']
      refine hlast p _ fun j => ?_
      have hlen := length_take' (𝒬.x₂ p) j.2
      by_cases hj : (j : ℕ) + 1 = 𝒬.m
      · rw [W.stateEarly_place Z (by rw [hlen, hj]), hL2, hm2, rms_one_apply, hZ6, zero_div]
      · rw [W.stateEarly_other Z (by rw [hlen]; exact hj), hval2 _ (hGt _ (hG2 p) _ j.2), hh,
          pickl _ _ (by rw [hlen]; exact hj), mul_zero]
    rw [← hW]
    refine ⟨⟨fun p hp => ?_, hO⟩, hE⟩
    rw [CausalNet.response, hdep, hX3 p (hGP p hp), hWr, hTab]
    rfl
  -- the network that writes nothing
  · intro p hp
    obtain ⟨W, hW⟩ : ∃ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O, W =
      transformer ε (withOutput (dropWrite 1 θ₁) Um) := ⟨_, rfl⟩
    have hL0 : W.layer 0 = blockLayer ε p0 := by rw [hW, hθ₁, hbl]; rfl
    have hL1 : W.layer 1 = blockLayer ε (noDown p1) := by rw [hW, hθ₁, hbl]; rfl
    have hL2 : W.layer 2 = blockLayer ε p2 := by rw [hW, hθ₁, hbl]; rfl
    have hdep : W.depth = 3 := by rw [hW]; rfl
    have hWr := hread W fun x o => by rw [hW, hθ₁]; rfl
    obtain ⟨-, -, hX1⟩ := hX W (fun a => by rw [hW, hθ₁]; rfl) hL0
    have hval1 : ∀ q ∈ G, (W.layer 1).message (W.state 1 q) (co 4) = v q.length q.getLast? := fun q hq => by
      rw [hL1]
      show (blockLayer ε p1).message _ _ = _
      rw [hm1, hX1 q hq, hv1 _ _ (hGl q hq) (hM q hq)]
    have hX2 : ∀ q ∈ G, W.state 2 q = z q 0 0 := by
      intro q hq
      have h1 := hsum1 W hval1 q hq (fun j => (W.layer 1).message (W.state 1 (q.take (j + 1)))) fun j => rfl
      show (W.layer 1).step (W.state 1 q) _ _ = _
      rw [hX1 q hq]
      rw [hL1] at h1 ⊢
      rw [hs1', h1, hz5]
    obtain ⟨k, hk, hkT⟩ := hsil p (hGP p hp)
    have h1 : W.response p = if hh' p = 0 then T p else S p := by
      rw [CausalNet.response, hdep]
      have h2 : W.state 3 p = (W.layer 2).step (W.state 2 p) p.length fun j =>
        (W.layer 2).message (W.state 2 (p.take (j + 1))) := rfl
      have h3 : ∀ j : Fin p.length, (W.layer 2).message (W.state 2 (p.take (j + 1))) (co 6) = 0 := fun j => by
        rw [hL2, hm2, hX2 _ (hGt p (hGP p hp) _ j.2), hzero]
      rw [h2, hX2 p (hGP p hp)]
      rw [hL2] at h3 ⊢
      rw [hstep2 p (hGP p hp) _ (Finset.sum_eq_zero fun j _ => h3 j) k hk, hWr, hTab, hkT]
    rw [← hW, h1]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The construction for the code `ξ` of a rectangular table and the removal of its component. -/
theorem exists_acquire [Fintype A] [DecidableEq A] [Fintype O] [Nonempty C] (𝒬 : RectPrefixes A U V C)
    (ξ : U × V → ℝ) (hl : ∀ u, ∑ v, ξ (u, v) = 0) (hr : ∀ v, ∑ u, ξ (u, v) = 0)
    (hu : ∑ x, ξ x ^ 2 = Fintype.card (U × V)) (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible 𝒬.bos p)
    (h2 : ∀ p, 𝒬.x₂ p ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 3 → ℕ) (θ₀ θ₁ : Theta A O d 3 w), Acquires 𝒬 ξ P ε θ₀ θ₁ := by
  obtain ⟨rem, hR⟩ : ∃ rem : (U × V → ℝ) → U × V → ℝ, rem = fun g x =>
    g x - ξ x * ((Fintype.card (U × V) : ℝ)⁻¹ * ∑ x', ξ x' * g x') := ⟨_, rfl⟩
  have e : ∀ {ι : Type} (f : U × V → ι → ℝ) x i,
      removed (uniformWeight (U × V)) ξ f x i = rem (fun x => f x i) x := fun f x i => by
    rw [hR]
    exact removed_coord ξ f x i
  obtain ⟨d, w, θ₀, θ₁, h⟩ := exists_acquire_rows (O := O) (R := Empty) 𝒬.toRowPrefixes ξ (fun i _ => i.elim)
    (fun _ _ i => i.elim) rem (fun j g x => by
      have h1 : ∑ x', ξ x' * g (𝒬.x₁ x')[j]? = 0 := by
        refine sum_role hl hr (fun x' => g (𝒬.x₁ x')[j]?) ?_
        rcases 𝒬.role j with h | h
        · exact Or.inl fun u v v' => congrArg g (h u v v')
        · exact Or.inr fun u u' v => congrArg g (h u u' v)
      rw [hR]
      show g (𝒬.x₁ x)[j]? - ξ x * (_ * ∑ x', ξ x' * g (𝒬.x₁ x')[j]?) = _
      rw [h1, mul_zero, mul_zero, sub_zero])
    (fun a x => (e (fun x (_ : Unit) => a * ξ x) x ()).symm.trans (removed_multiple hu (a := a) (fun _ => rfl) x))
    P hP h2 hε
  refine ⟨d, w, θ₀, θ₁, ?_, fun T S => ?_⟩
  · obtain ⟨a, i, _, ha, hc⟩ := h.code
    exact ⟨a, i, ha, fun U x => ⟨(hc U x).1, (hc U x).2.1⟩⟩
  · obtain ⟨Um, h1, h3, h4, h5⟩ := h.table T S
    refine ⟨Um, h1, fun p => Eq.trans ?_ (h3 p), fun p => Eq.trans ?_ (h4 p), h5⟩
    · exact congrArg (fun I => (transformer ε (withOutput θ₁ Um)).responseCut 𝒬.m I (𝒬.x₂ p))
        (funext fun k => funext fun j => funext fun i =>
          e (fun x => (transformer ε (withOutput θ₁ Um)).sent (𝒬.x₁ x) k j) p.1 i)
    · exact congrArg (fun Z => (transformer ε (withOutput θ₁ Um)).readout
        ((transformer ε (withOutput θ₁ Um)).stateEarly 1 𝒬.m Z (transformer ε (withOutput θ₁ Um)).depth (𝒬.x₂ p)))
        (funext fun i => congrArg ((transformer ε (withOutput θ₁ Um)).state 1 (𝒬.x₁ p.1) i + ·)
          (e (fun x => (transformer ε (withOutput θ₁ Um)).state 2 (𝒬.x₁ x) -
            (transformer ε (withOutput θ₁ Um)).state 1 (𝒬.x₁ x)) p.1 i))

end Construction

end
end LTIntRelease.LTInt.Ch5
