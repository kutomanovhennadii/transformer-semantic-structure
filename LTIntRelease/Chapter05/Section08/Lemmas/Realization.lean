/- Helper lemmas of Theorem 534: the internal weights of one transformer of six blocks for which an
independent choice of the output matrix gives any natural logits on the given prefixes together with any
logits after the replacement of the component `χ` of the messages of the first prefix. -/
import LTIntRelease.Chapter05.Section08.Lemmas.Blocks
import LTIntRelease.Chapter05.Section08.Lemmas.Continuation

namespace LTIntRelease.LTInt.Ch5
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### The coordinates of the state -/

/-- The eight service coordinates. -/
def co {N : ℕ} (i : Fin 8) : Fin (N + 7 + 1) := ⟨i.val, by omega⟩

/-- The coordinates of the last write, one for each required state. -/
def hot {N : ℕ} (i : Fin N) : Fin (N + 7 + 1) := ⟨8 + i.val, by omega⟩

theorem co_inj {N : ℕ} {i j : Fin 8} : (co i : Fin (N + 7 + 1)) = co j ↔ i = j :=
  ⟨fun h => Fin.ext (show i.val = j.val from congrArg (fun k : Fin (N + 7 + 1) => k.val) h),
    fun h => by rw [h]⟩

theorem hot_inj {N : ℕ} {i j : Fin N} : (hot i : Fin (N + 7 + 1)) = hot j ↔ i = j :=
  ⟨fun h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)), fun h => by rw [h]⟩

/-- The state with the given service coordinates and zero others. -/
def st {N : ℕ} (x : Fin 8 → ℝ) : Fin (N + 7 + 1) → ℝ := fun j => if h : j.val < 8 then x ⟨j.val, h⟩ else 0

theorem st_co {N : ℕ} (x : Fin 8 → ℝ) (i : Fin 8) : (st x : Fin (N + 7 + 1) → ℝ) (co i) = x i :=
  dif_pos i.2

theorem st_hot {N : ℕ} (x : Fin 8 → ℝ) (i : Fin N) : (st x : Fin (N + 7 + 1) → ℝ) (hot i) = 0 :=
  dif_neg (by show ¬ 8 + i.val < 8; omega)

theorem st_add {N : ℕ} (x : Fin 8 → ℝ) (i : Fin 8) (v : ℝ) :
    (st x + Pi.single (co i) v : Fin (N + 7 + 1) → ℝ) = st (x + Pi.single i v) := by
  funext j
  by_cases h : j.val < 8
  · obtain ⟨i', hi'⟩ : ∃ i' : Fin 8, j = co i' := ⟨⟨j.val, h⟩, rfl⟩
    rw [hi', Pi.add_apply, st_co, st_co, Pi.add_apply, Pi.single_apply, Pi.single_apply]
    simp only [co_inj]
  · have h1 : ∀ x : Fin 8 → ℝ, (st x : Fin (N + 7 + 1) → ℝ) j = 0 := fun x => dif_neg h
    have h2 : j ≠ co i := fun e => h (by rw [e]; exact i.2)
    rw [Pi.add_apply, h1, h1, Pi.single_apply, if_neg h2, add_zero]

section Codes
variable {A : Type} [Fintype A] [DecidableEq A]

/-- The number of a token. -/
def tokenNum (a : A) : ℕ := (Fintype.equivFin A a).val

/-- The state with the last token `o` and the written coordinates: the inverse length `r`, the code `c` of the
position and the token, its mean `b`, the write `h` and its mean `m`. -/
def codeState {N : ℕ} (bos : A) (o : Option A) (r c b h m : ℝ) : Fin (N + 7 + 1) → ℝ :=
  st ![1, if o = some bos then 1 else 0, o.elim 0 fun a => (tokenNum a : ℝ), r, c, b, h, m]

variable {N : ℕ} (bos : A) (o : Option A) (r c b h m x : ℝ)

theorem codeState_three : (codeState bos o 0 c b h m + Pi.single (co 3) x : Fin (N + 7 + 1) → ℝ) =
    codeState bos o x c b h m := by
  unfold codeState
  rw [st_add]
  refine congrArg st (funext fun i => ?_)
  rw [Pi.add_apply, Pi.single_apply]
  fin_cases i <;> simp

theorem codeState_four : (codeState bos o r 0 b h m + Pi.single (co 4) x : Fin (N + 7 + 1) → ℝ) =
    codeState bos o r x b h m := by
  unfold codeState
  rw [st_add]
  refine congrArg st (funext fun i => ?_)
  rw [Pi.add_apply, Pi.single_apply]
  fin_cases i <;> simp

theorem codeState_five : (codeState bos o r c 0 h m + Pi.single (co 5) x : Fin (N + 7 + 1) → ℝ) =
    codeState bos o r c x h m := by
  unfold codeState
  rw [st_add]
  refine congrArg st (funext fun i => ?_)
  rw [Pi.add_apply, Pi.single_apply]
  fin_cases i <;> simp

theorem codeState_six : (codeState bos o r c b 0 m + Pi.single (co 6) x : Fin (N + 7 + 1) → ℝ) =
    codeState bos o r c b x m := by
  unfold codeState
  rw [st_add]
  refine congrArg st (funext fun i => ?_)
  rw [Pi.add_apply, Pi.single_apply]
  fin_cases i <;> simp

theorem codeState_seven : (codeState bos o r c b h 0 + Pi.single (co 7) x : Fin (N + 7 + 1) → ℝ) =
    codeState bos o r c b h x := by
  unfold codeState
  rw [st_add]
  refine congrArg st (funext fun i => ?_)
  rw [Pi.add_apply, Pi.single_apply]
  fin_cases i <;> simp

theorem codeState_co (i : Fin 8) : (codeState bos o r c b h m : Fin (N + 7 + 1) → ℝ) (co i) =
    (![1, if o = some bos then 1 else 0, o.elim 0 fun a => (tokenNum a : ℝ), r, c, b, h, m] : Fin 8 → ℝ) i :=
  st_co _ i

/-- The codes of the first two blocks: `κ` is the value sent by the initial symbol, `v` the value sent by the
pair of a position and a token; the sum of the values `v` over a prefix determines the prefix. -/
theorem exists_codes (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : ℝ) (v c : ℕ → Option A → ℝ), 0 < κ ∧
      (∀ o, rmsNorm ε 1 0 (codeState bos o 0 0 0 0 0 : Fin (N + 7 + 1) → ℝ) (co 1) =
        if o = some bos then κ else 0) ∧
      (∀ n o, 1 ≤ n → n ≤ M →
        rmsNorm ε 1 0 (codeState bos o (κ / n) (c n o) 0 0 0 : Fin (N + 7 + 1) → ℝ) (co 4) = v n o) ∧
      ∀ p q : List A, p.length = q.length →
        ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? = ∑ j : Fin q.length, v (j + 1) q[(j : ℕ)]? → p = q := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = rmsNorm ε 1 0 (codeState bos (some bos) 0 0 0 0 0 : Fin (N + 7 + 1) → ℝ) (co 1) :=
    ⟨_, rfl⟩
  have hD : ∀ z : Fin (N + 7 + 1) → ℝ, 0 < Real.sqrt ((∑ j, z j ^ 2) / ((N + 7 + 1 : ℕ) : ℝ) + ε) := fun z =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
      (div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg _)) hε)
  have hκ0 : 0 < κ := by
    rw [hκ, rms_one_apply, codeState_co]
    refine div_pos ?_ (hD _)
    simp
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = Fintype.card A + 1 := ⟨_, rfl⟩
  have hB1 : (1 : ℝ) ≤ B := by rw [hB]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
  have hnum : ∀ a : A, tokenNum a < B := fun a => by
    rw [hB]
    exact (Fintype.equivFin A a).2.trans (Nat.lt_succ_self _)
  have hinj : Function.Injective (tokenNum (A := A)) := fun a a' h =>
    (Fintype.equivFin A).injective (Fin.ext h)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (2 * (B : ℝ) ^ (M + 1))⁻¹ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Option A → ℝ, v = fun n o =>
    δ * ((o.elim 0 fun a => (tokenNum a : ℝ)) * (B : ℝ) ^ (n - 1)) := ⟨_, rfl⟩
  have hvb : ∀ n o, n ≤ M → |v n o| ≤ 1 / 2 := by
    intro n o hn
    have h1 : 0 ≤ (o.elim 0 fun a => (tokenNum a : ℝ)) ∧ (o.elim 0 fun a => (tokenNum a : ℝ)) ≤ B := by
      cases o with
      | none => exact ⟨le_rfl, Nat.cast_nonneg _⟩
      | some a => exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 (hnum a).le⟩
    have h2 : (B : ℝ) ^ (n - 1) ≤ (B : ℝ) ^ M := pow_le_pow_right₀ hB1 (by omega)
    have h3 : (0 : ℝ) ≤ (B : ℝ) ^ (n - 1) := by positivity
    rw [hv]
    show |δ * _| ≤ _
    rw [abs_of_nonneg (mul_nonneg hδ0.le (mul_nonneg h1.1 h3))]
    calc δ * ((o.elim 0 fun a => (tokenNum a : ℝ)) * (B : ℝ) ^ (n - 1))
        ≤ δ * (B * (B : ℝ) ^ M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1.2 h2 h3 (Nat.cast_nonneg _)) hδ0.le
      _ = 1 / 2 := by
          rw [hδ, pow_succ]
          have : (B : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  have hex : ∀ n o, ∃ c, n ≤ M →
      rmsNorm ε 1 0 (codeState bos o (κ / n) c 0 0 0 : Fin (N + 7 + 1) → ℝ) (co 4) = v n o := by
    intro n o
    by_cases hn : n ≤ M
    · obtain ⟨c, hc⟩ := exists_write hε (codeState bos o (κ / n) 0 0 0 0 : Fin (N + 7 + 1) → ℝ) (co 4)
        (by rw [codeState_co]; simp) (hvb n o hn)
      rw [codeState_four] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose c hc using hex
  refine ⟨κ, v, c, hκ0, fun o => ?_, fun n o _ hn => hc n o hn, fun p q hl h => ?_⟩
  · by_cases ho : o = some bos
    · rw [if_pos ho, ho, hκ]
    · rw [if_neg ho, rms_one_apply, codeState_co]
      simp [ho]
  · rw [hv] at h
    simp only [Nat.add_sub_cancel, ← Finset.mul_sum] at h
    exact digits_inj hinj hnum (B := (B : ℝ)) rfl p q hl (mul_left_cancel₀ hδ0.ne' h)

end Codes

/-! ### The set of prefixes and the write of `χ` -/

section Prefixes
variable {A : Type} [DecidableEq A] (ℒ : TwoPrefixes A)

/-- All nonempty prefixes of the given prefixes and of the second prefixes. -/
def prefixSet (P : Finset (List A)) : Finset (List A) :=
  ((P ∪ univ.image ℒ.x₂).biUnion fun p => p.inits.toFinset).filter (· ≠ [])

variable {ℒ}

theorem mem_prefixSet {P : Finset (List A)} {p : List A} :
    p ∈ prefixSet ℒ P ↔ (∃ q ∈ P ∪ univ.image ℒ.x₂, p <+: q) ∧ p ≠ [] := by
  simp only [prefixSet, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

theorem prefixSet_take {P : Finset (List A)} {p : List A} (hp : p ∈ prefixSet ℒ P) {j : ℕ}
    (hj : j < p.length) : p.take (j + 1) ∈ prefixSet ℒ P := by
  obtain ⟨⟨q, hq, hpq⟩, -⟩ := mem_prefixSet.1 hp
  refine mem_prefixSet.2 ⟨⟨q, hq, (List.take_prefix _ _).trans hpq⟩, fun h => ?_⟩
  have := length_take' p hj
  rw [h] at this
  simp at this

theorem prefixSet_adm {P : Finset (List A)} (hP : ∀ p ∈ P, Admissible ℒ.bos p) {p : List A}
    (hp : p ∈ prefixSet ℒ P) : Admissible ℒ.bos p := by
  obtain ⟨⟨q, hq, hpq⟩, hne⟩ := mem_prefixSet.1 hp
  rcases Finset.mem_union.1 hq with h | h
  · exact (hP q h).of_prefix hpq hne
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h
    exact (ℒ.adm s).of_prefix hpq hne

theorem x₁_inj : Function.Injective ℒ.x₁ := fun s s' h => by
  have := ℒ.inj (a₁ := (s, true)) (a₂ := (s', true)) (by show ℒ.x₁ s ++ _ = ℒ.x₁ s' ++ _; rw [h])
  exact congrArg Prod.fst this

theorem x₁_ne (s : Bool × Bool) : ℒ.x₁ s ≠ [] := fun h => by
  obtain ⟨c, hc⟩ := ℒ.last
  have := hc s
  rw [h] at this
  simp at this

theorem m_pos : 0 < ℒ.m := by
  rw [← ℒ.len (true, true)]
  exact List.length_pos_iff.2 (x₁_ne _)

theorem x₂_mem (P : Finset (List A)) (s : (Bool × Bool) × Bool) : ℒ.x₂ s ∈ prefixSet ℒ P :=
  mem_prefixSet.2 ⟨⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)),
    List.prefix_rfl⟩, fun h => x₁_ne s.1 (List.append_eq_nil_iff.1 h).1⟩

theorem x₁_mem (P : Finset (List A)) (s : Bool × Bool) : ℒ.x₁ s ∈ prefixSet ℒ P :=
  mem_prefixSet.2 ⟨⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, true))),
    List.prefix_append _ _⟩, x₁_ne s⟩

theorem mem_of_mem {P : Finset (List A)} (hP : ∀ p ∈ P, Admissible ℒ.bos p) {p : List A} (hp : p ∈ P) :
    p ∈ prefixSet ℒ P :=
  mem_prefixSet.2 ⟨⟨_, Finset.mem_union_left _ hp, List.prefix_rfl⟩, fun h => by
    obtain ⟨q, hq, -⟩ := hP p hp
    rw [h] at hq
    simp at hq⟩

theorem x₂_length (s : (Bool × Bool) × Bool) : ℒ.m < (ℒ.x₂ s).length := by
  show _ < (ℒ.x₁ s.1 ++ ℒ.t s.2).length
  rw [List.length_append, ℒ.len]
  have := List.length_pos_iff.2 (ℒ.t_ne s.2)
  omega

theorem x₂_take (s : (Bool × Bool) × Bool) : (ℒ.x₂ s).take ℒ.m = ℒ.x₁ s.1 := List.take_left' (ℒ.len _)

variable (ℒ)

/-- The value sent after the second block: `χ/2` at the first prefixes and `0` at the others. -/
def chiWrite (p : List A) : ℝ := ∑ s, if p = ℒ.x₁ s then chi s / 2 else 0

theorem chiWrite_x₁ (s : Bool × Bool) : chiWrite ℒ (ℒ.x₁ s) = chi s / 2 := by
  unfold chiWrite
  simp only [x₁_inj.eq_iff]
  rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]

theorem chiWrite_zero {p : List A} (h : p.length ≠ ℒ.m) : chiWrite ℒ p = 0 :=
  Finset.sum_eq_zero fun s _ => if_neg fun e => h (by rw [e, ℒ.len])

theorem abs_chiWrite (p : List A) : |chiWrite ℒ p| ≤ 1 / 2 := by
  by_cases h : ∃ s, p = ℒ.x₁ s
  · obtain ⟨s, rfl⟩ := h
    rw [chiWrite_x₁]
    rcases s with ⟨_ | _, _ | _⟩ <;> norm_num [chi, sg, abs_of_nonneg, abs_of_neg]
  · have : chiWrite ℒ p = 0 := Finset.sum_eq_zero fun s _ => if_neg fun e => h ⟨s, e⟩
    rw [this, abs_zero]
    norm_num

/-- The sum of the values sent by the positions of a prefix that extends `x₁(s)`. -/
theorem sum_chiWrite {p : List A} {s : Bool × Bool} (hm : ℒ.m ≤ p.length) (hs : p.take ℒ.m = ℒ.x₁ s) :
    ∑ j : Fin p.length, chiWrite ℒ (p.take (j + 1)) = chi s / 2 := by
  have h0 := m_pos (ℒ := ℒ)
  have h1 : ℒ.m - 1 + 1 = ℒ.m := by omega
  rw [Finset.sum_eq_single (⟨ℒ.m - 1, by omega⟩ : Fin p.length)]
  · show chiWrite ℒ (p.take (ℒ.m - 1 + 1)) = _
    rw [h1, hs, chiWrite_x₁]
  · intro j _ hj
    refine chiWrite_zero ℒ fun h => hj (Fin.ext ?_)
    rw [length_take' _ j.2] at h
    show (j : ℕ) = ℒ.m - 1
    omega
  · exact fun h => absurd (Finset.mem_univ _) h

end Prefixes

/-! ### The weights -/

section Weights
variable {A O : Type} {d : ℕ}

/-- The parameters with the given embedding and blocks, unit gains and zero output matrix. -/
def mkTheta (E : A → Fin (d + 1) → ℝ) {L : ℕ} (bl : Fin L → Σ w, (BlockSlot d w → ℝ)) :
    Theta A O d L (fun l => (bl l).1)
  | .inl q => E q.1 q.2
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr ⟨l, q⟩)) => (bl l).2 q

/-- The internal weights `θ₀` realize all assignments: the output matrix alone gives any natural logits on the
prefixes of `P` together with any logits after the replacement of the component `χ` of the messages of the first
prefix by zero or by the opposite value. All queries are zero. -/
structure Realizes [Fintype A] [Fintype O] {L : ℕ} {w : Fin L → ℕ} (ℒ : TwoPrefixes A)
    (P : Finset (List A)) (ε : ℝ) (θ₀ : Theta A O d L w) : Prop where
  mixed : ∀ (T : List A → O → ℝ) (Tm : (Bool × Bool) × Bool → Bool → O → ℝ), ∃ U,
    (∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p) ∧
      ∀ s b, (transformer ε (withOutput θ₀ U)).readMix ℒ s.1 (side s.1 b) (ℒ.t s.2) = Tm s b
  mean : ∀ l, queryKey (layerWeights θ₀ l) false = 0

/-- Any natural logits together with any logits after the removal. -/
theorem Realizes.table [Fintype A] [Fintype O] {L : ℕ} {w : Fin L → ℕ} {ℒ : TwoPrefixes A} {P : Finset (List A)}
    {ε : ℝ} {θ₀ : Theta A O d L w} (h : Realizes ℒ P ε θ₀) (T : List A → O → ℝ)
    (Tm : (Bool × Bool) × Bool → O → ℝ) : ∃ U,
    (∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p) ∧
      ∀ s, (transformer ε (withOutput θ₀ U)).responseRem ℒ s = Tm s := by
  obtain ⟨U, h1, h2⟩ := h.mixed T fun s _ => Tm s
  exact ⟨U, h1, fun s => (CausalNet.responseRem_eq _ ℒ s).trans (h2 s false)⟩

theorem exists_realization [Fintype A] [Fintype O] [DecidableEq A] (ℒ : TwoPrefixes A)
    (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ) (θ₀ : Theta A O d 6 w), Realizes ℒ P ε θ₀ := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = prefixSet ℒ P := ⟨_, rfl⟩
  have hGt : ∀ p ∈ G, ∀ j < p.length, p.take (j + 1) ∈ G := fun p hp j hj => by
    rw [hG] at hp ⊢
    exact prefixSet_take hp hj
  have hGa : ∀ p ∈ G, Admissible ℒ.bos p := fun p hp => prefixSet_adm hP (hG ▸ hp)
  have hGn : ∀ p ∈ G, p ≠ [] := fun p hp => (mem_prefixSet.1 (hG ▸ hp)).2
  have hGl : ∀ p ∈ G, 1 ≤ p.length := fun p hp => List.length_pos_iff.2 (hGn p hp)
  have hG1 : ∀ s, ℒ.x₁ s ∈ G := fun s => hG ▸ x₁_mem P s
  have hG2 : ∀ s, ℒ.x₂ s ∈ G := fun s => hG ▸ x₂_mem P s
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ G, p.length ≤ M := ⟨G.sup List.length, fun p hp => Finset.le_sup hp⟩
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (({p // p ∈ G} ⊕ (((Bool × Bool) × Bool) × Bool)) ≃ Fin N) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨κ, v, c, hκ, hv0, hv1, hvinj⟩ := exists_codes (N := N) ℒ.bos M hε
  have hd : 0 < N + 7 := by omega
  -- the first block
  obtain ⟨p0, hq0, hm0, hs0⟩ := block_fit hd (K := Fin M × A)
    (fun q => (codeState ℒ.bos (some q.2) (κ / ((q.1.val + 1 : ℕ) : ℝ)) 0 0 0 0 : Fin (N + 7 + 1) → ℝ))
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
  -- the mean code of a prefix and the write of `χ`
  obtain ⟨b, hb⟩ : ∃ b : List A → ℝ, b = fun p => (p.length : ℝ)⁻¹ *
    ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? := ⟨_, rfl⟩
  have hhex : ∀ p : List A, ∃ h, rmsNorm ε 1 0 (codeState ℒ.bos p.getLast? (κ / p.length)
      (c p.length p.getLast?) (b p) h 0 : Fin (N + 7 + 1) → ℝ) (co 6) = chiWrite ℒ p := by
    intro p
    obtain ⟨h, hh⟩ := exists_write hε (codeState ℒ.bos p.getLast? (κ / p.length)
      (c p.length p.getLast?) (b p) 0 0 : Fin (N + 7 + 1) → ℝ) (co 6) (by rw [codeState_co]; rfl)
      (abs_chiWrite ℒ p)
    rw [codeState_six] at hh
    exact ⟨h, hh⟩
  choose h hh using hhex
  obtain ⟨z, hz⟩ : ∃ z : List A → ℝ → ℝ → Fin (N + 7 + 1) → ℝ, z = fun p x m =>
    codeState ℒ.bos p.getLast? (κ / p.length) (c p.length p.getLast?) (b p) x m := ⟨_, rfl⟩
  have hzinj : ∀ p ∈ G, ∀ q ∈ G, ∀ x x' m m', z p x m = z q x' m' → p = q ∧ m = m' := by
    intro p hp q hq x x' m m' he
    rw [hz] at he
    have h3 := congrFun he (co 3)
    have h5 := congrFun he (co 5)
    have h7 := congrFun he (co 7)
    simp only [codeState_co] at h3 h5 h7
    have h3' : κ / (p.length : ℝ) = κ / (q.length : ℝ) := h3
    have h5' : b p = b q := h5
    have hp0 : (p.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hGl p hp))
    have hq0 : (q.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hGl q hq))
    have hl : p.length = q.length := by
      rw [div_eq_div_iff hp0 hq0] at h3'
      exact (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hκ.ne' h3')).symm
    refine ⟨hvinj p q hl ?_, h7⟩
    rw [hb] at h5'
    have h5'' : (p.length : ℝ)⁻¹ * ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? =
      (q.length : ℝ)⁻¹ * ∑ j : Fin q.length, v (j + 1) q[(j : ℕ)]? := h5'
    rw [show (q.length : ℝ) = p.length by rw [hl]] at h5''
    exact mul_left_cancel₀ (inv_ne_zero hp0) h5''
  -- the second block
  obtain ⟨p1, hq1, hm1, hs1⟩ := block_fit hd (K := {p // p ∈ G}) (fun p => z p.1 0 0)
    (fun p q he => Subtype.ext (hzinj p.1 p.2 q.1 q.2 _ _ _ _ he).1)
    (co 0) (co 4) (co 5) (fun q => by rw [hz]; exact codeState_co ..)
    (fun p => Pi.single (co 6) (h p.1)) hε
  -- the third block
  obtain ⟨μ, hμ⟩ : ∃ μ : List A → ℝ, μ = fun p => (p.length : ℝ)⁻¹ *
    ∑ j : Fin p.length, chiWrite ℒ (p.take (j + 1)) := ⟨_, rfl⟩
  have hlen : ∀ s, ((ℒ.x₂ s).length : ℝ)⁻¹ ≠ 0 := fun s =>
    inv_ne_zero (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hGl _ (hG2 s))))
  have hμ2 : ∀ s b, μ (ℒ.x₂ s) ≠ ((ℒ.x₂ s).length : ℝ)⁻¹ * (side s.1 b / 2) := by
    intro s b he
    rw [hμ] at he
    have he' : ((ℒ.x₂ s).length : ℝ)⁻¹ * ∑ j : Fin (ℒ.x₂ s).length, chiWrite ℒ ((ℒ.x₂ s).take (j + 1)) =
      ((ℒ.x₂ s).length : ℝ)⁻¹ * (side s.1 b / 2) := he
    rw [sum_chiWrite ℒ (x₂_length s).le (x₂_take s)] at he'
    have h1 := mul_left_cancel₀ (hlen s) he'
    exact side_ne s.1 b (by linarith)
  obtain ⟨φ, hφ⟩ : ∃ φ : ({p // p ∈ G} ⊕ (((Bool × Bool) × Bool) × Bool)) → Fin (N + 7 + 1) → ℝ, φ =
    Sum.elim (fun p => z p.1 (h p.1) (μ p.1)) (fun k => z (ℒ.x₂ k.1) (h (ℒ.x₂ k.1))
      (((ℒ.x₂ k.1).length : ℝ)⁻¹ * (side k.1.1 k.2 / 2))) := ⟨_, rfl⟩
  have hφinj : Function.Injective φ := by
    rw [hφ]
    rintro (p | ⟨s, b⟩) (q | ⟨s', b'⟩) he
    · exact congrArg Sum.inl (Subtype.ext (hzinj _ p.2 _ q.2 _ _ _ _ he).1)
    · obtain ⟨h1, h2⟩ := hzinj _ p.2 _ (hG2 s') _ _ _ _ he
      rw [h1] at h2
      exact absurd h2 (hμ2 s' b')
    · obtain ⟨h1, h2⟩ := hzinj _ (hG2 s) _ q.2 _ _ _ _ he
      rw [← h1] at h2
      exact absurd h2.symm (hμ2 s b)
    · obtain ⟨h1, h2⟩ := hzinj _ (hG2 s) _ (hG2 s') _ _ _ _ he
      obtain rfl : s = s' := ℒ.inj h1
      have h3 := mul_left_cancel₀ (hlen s) h2
      have h4 : b = b' := side_inj s.1 (by linarith)
      rw [h4]
  have hφhot : ∀ k i, φ k (hot i) = 0 := by
    rintro (p | s) i <;> rw [hφ, hz] <;> exact st_hot _ i
  have hfex : ∀ k, ∃ f, rmsNorm ε 1 0 (φ k + Pi.single (hot (e k)) f) (hot (e k)) = 1 / 2 := fun k =>
    exists_write hε (φ k) (hot (e k)) (hφhot k _) (by rw [abs_of_nonneg] <;> norm_num)
  choose f hf using hfex
  obtain ⟨p2, hq2, hm2, hs2⟩ := block_fit hd (K := {p // p ∈ G} ⊕ (((Bool × Bool) × Bool) × Bool)) φ hφinj
    (co 0) (co 6) (co 7) (by rintro (p | s) <;> rw [hφ, hz] <;> exact codeState_co ..)
    (fun k => Pi.single (hot (e k)) (f k)) hε
  -- the parameters
  obtain ⟨bl, hbl⟩ : ∃ bl : Fin 6 → Σ w, (BlockSlot (N + 7) w → ℝ), bl =
    ![⟨_, p0⟩, ⟨_, p1⟩, ⟨_, p2⟩, ⟨0, mkBlock 0 0 0 0 0⟩, ⟨0, mkBlock 0 0 0 0 0⟩, ⟨0, mkBlock 0 0 0 0 0⟩] :=
    ⟨_, rfl⟩
  refine ⟨N + 7, fun l => (bl l).1,
    mkTheta (fun a => codeState ℒ.bos (some a) 0 0 0 0 0) bl, ⟨fun T Tm => ?_, fun l => ?_⟩⟩
  swap
  · show queryKey (bl l).2 false = 0
    rw [hbl]
    fin_cases l
    · exact hq0
    · exact hq1
    · exact hq2
    all_goals rfl
  obtain ⟨Tab, hTab⟩ : ∃ Tab : ({p // p ∈ G} ⊕ (((Bool × Bool) × Bool) × Bool)) → O → ℝ, Tab =
    Sum.elim (fun p => T p.1) (fun k => Tm k.1 k.2) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : O → Fin (N + 7 + 1) → ℝ, U = fun o j =>
    ∑ i : Fin N, if j = hot i then 2 * Tab (e.symm i) o else 0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : CausalNet A (Fin (N + 7 + 1) → ℝ) (Fin (N + 7 + 1) → ℝ) O, W =
    transformer ε (withOutput (mkTheta (fun a => codeState ℒ.bos (some a) 0 0 0 0 0) bl) U) := ⟨_, rfl⟩
  have hL0 : W.layer 0 = blockLayer ε p0 := by rw [hW, hbl]; rfl
  have hL1 : W.layer 1 = blockLayer ε p1 := by rw [hW, hbl]; rfl
  have hL2 : W.layer 2 = blockLayer ε p2 := by rw [hW, hbl]; rfl
  have hL3 : ∀ k, 3 ≤ k → ∀ x n Ms, (W.layer k).step x n Ms = x := by
    intro k hk x n Ms
    by_cases hk6 : k < 6
    · have : W.layer k = blockLayer ε (bl ⟨k, hk6⟩).2 := by
        rw [hW]
        exact dif_pos hk6
      rw [this, hbl]
      interval_cases k <;> exact idle_step ε x n Ms
    · have : W.layer k = ⟨fun x => x, fun x _ _ => x⟩ := by
        rw [hW]
        exact dif_neg hk6
      rw [this]
  have hread : ∀ k, W.readout (φ k + Pi.single (hot (e k)) (f k)) = Tab k := by
    intro k
    funext o
    have h1 : W.readout (φ k + Pi.single (hot (e k)) (f k)) o =
        ∑ j, U o j * rmsNorm ε 1 0 (φ k + Pi.single (hot (e k)) (f k)) j := by rw [hW]; rfl
    have h2 : ∀ i, rmsNorm ε 1 0 (φ k + Pi.single (hot (e k)) (f k)) (hot i) =
        if i = e k then 1 / 2 else 0 := by
      intro i
      by_cases hi : i = e k
      · rw [if_pos hi, hi, hf]
      · rw [if_neg hi, rms_one_apply, Pi.add_apply, hφhot, Pi.single_apply,
          if_neg fun h => hi (hot_inj.1 h), add_zero, zero_div]
    rw [h1, hU]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, h2, mul_ite, mul_zero]
    rw [e.symm_apply_apply]
    ring
  -- the natural states
  have hX0 : ∀ p ∈ G, W.state 0 p = codeState ℒ.bos p.getLast? 0 0 0 0 0 := by
    intro p hp
    show (p.getLast?).elim 0 W.embed = _
    cases hl : p.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) (hGn p hp)
    | some a =>
      show W.embed a = _
      rw [hW]
      rfl
  have hval0 : ∀ q ∈ G, (W.layer 0).message (W.state 0 q) (co 1) =
      (fun (_ : ℕ) (o : Option A) => if o = some ℒ.bos then κ else 0) q.length q.getLast? := by
    intro q hq
    rw [hL0, hm0, hX0 q hq, hv0]
  have hstep0 : ∀ p ∈ G, ∀ Ms : Fin p.length → Fin (N + 7 + 1) → ℝ,
      (∀ j, Ms j (co 1) = (W.layer 0).message (W.state 0 (p.take (j + 1))) (co 1)) →
      (W.layer 0).step (W.state 0 p) p.length Ms =
        codeState ℒ.bos p.getLast? (κ / p.length) (c p.length p.getLast?) 0 0 0 := by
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
      codeState ℒ.bos p.getLast? (κ / p.length) (c p.length p.getLast?) 0 0 0 := fun p hp =>
    hstep0 p hp _ fun j => rfl
  have hval1 : ∀ q ∈ G, (W.layer 1).message (W.state 1 q) (co 4) = v q.length q.getLast? := by
    intro q hq
    rw [hL1, hm1, hX1 q hq, hv1 _ _ (hGl q hq) (hM q hq)]
  have hstep1 : ∀ p ∈ G, ∀ Ms : Fin p.length → Fin (N + 7 + 1) → ℝ,
      (∀ j, Ms j (co 4) = (W.layer 1).message (W.state 1 (p.take (j + 1))) (co 4)) →
      (W.layer 1).step (W.state 1 p) p.length Ms = z p (h p) 0 := by
    intro p hp Ms hMs
    have hsum : ∑ j, Ms j (co 4) = ∑ j : Fin p.length, v (j + 1) p[(j : ℕ)]? := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hMs, hval1 _ (hGt p hp _ j.2), take_getLast? _ j.2, length_take' _ j.2]
    rw [hX1 p hp, hL1]
    refine (hs1 _ _ Ms ⟨p, hp⟩ ?_).trans ?_
    · show z p 0 0 = _
      rw [hsum, codeState_five, hz, hb]
    · show z p 0 0 + Pi.single (co 6) (h p) = _
      rw [hz]
      exact codeState_six ..
  have hX2 : ∀ p ∈ G, W.state 2 p = z p (h p) 0 := fun p hp => hstep1 p hp _ fun j => rfl
  have hval2 : ∀ q ∈ G, (W.layer 2).message (W.state 2 q) (co 6) = chiWrite ℒ q := by
    intro q hq
    rw [hL2, hm2, hX2 q hq, hz]
    exact hh q
  have hX3 : ∀ p (hp : p ∈ G), W.state 3 p =
      φ (.inl ⟨p, hp⟩) + Pi.single (hot (e (.inl ⟨p, hp⟩))) (f (.inl ⟨p, hp⟩)) := by
    intro p hp
    show (W.layer 2).step (W.state 2 p) p.length _ = _
    have hsum : ∑ j : Fin p.length, (W.layer 2).message (W.state 2 (p.take (j + 1))) (co 6) =
        ∑ j : Fin p.length, chiWrite ℒ (p.take (j + 1)) :=
      Finset.sum_congr rfl fun j _ => hval2 _ (hGt p hp _ j.2)
    rw [hX2 p hp]
    conv_lhs => rw [hL2]
    refine hs2 _ _ _ (.inl ⟨p, hp⟩) ?_
    rw [hL2] at hsum
    rw [hsum, hφ]
    show z p (h p) (μ p) = _
    rw [hz, hμ]
    exact (codeState_seven ..).symm
  -- the states after the replacement of the component
  have hR1 : ∀ s c q, q ≠ [] → ℒ.x₁ s ++ q ∈ (G : Set (List A)) →
      W.cont ℒ.m (W.mixCache ℒ s c) 1 q = W.state 1 (ℒ.x₁ s ++ q) := by
    intro s c
    refine cont_eq_state W ℒ (G : Set (List A)) (fun p hp => hGt p hp) hG1 0 (co 1)
      (fun _ o => if o = some ℒ.bos then κ else 0) hval0
      (fun p hp Ms hMs => ?_) s c fun q hq _ => W.cont_zero ℒ s _ hq
    rw [hstep0 p hp Ms hMs, hX1 p hp]
  have hR2 : ∀ s c q, q ≠ [] → ℒ.x₁ s ++ q ∈ (G : Set (List A)) →
      W.cont ℒ.m (W.mixCache ℒ s c) 2 q = W.state 2 (ℒ.x₁ s ++ q) := by
    intro s c
    refine cont_eq_state W ℒ (G : Set (List A)) (fun p hp => hGt p hp) hG1 1 (co 4) _ hval1
      (fun p hp Ms hMs => ?_) s c (hR1 s c)
    rw [hstep1 p hp Ms hMs, hX2 p hp]
  have hR3 : ∀ s b, W.cont ℒ.m (W.mixCache ℒ s.1 (side s.1 b)) 3 (ℒ.t s.2) =
      φ (.inr (s, b)) + Pi.single (hot (e (.inr (s, b)))) (f (.inr (s, b))) := by
    intro s b
    have hmem : ℒ.x₁ s.1 ++ ℒ.t s.2 ∈ G := hG2 s
    rw [W.cont_step ℒ s.1, hR2 s.1 _ _ (ℒ.t_ne _) hmem, hX2 _ hmem]
    have hsum : ∀ j : Fin (ℒ.x₁ s.1 ++ ℒ.t s.2).length, (if (j : ℕ) < ℒ.m then
        W.mixCache ℒ s.1 (side s.1 b) 2 j else (W.layer 2).message (W.cont ℒ.m (W.mixCache ℒ s.1 (side s.1 b)) 2
          ((ℒ.t s.2).take (j + 1 - ℒ.m)))) (co 6) = if (j : ℕ) + 1 = ℒ.m then side s.1 b / 2 else 0 := by
      intro j
      by_cases hj : (j : ℕ) < ℒ.m
      · rw [if_pos hj, mixCache_apply]
        have hl : ∀ s', (j : ℕ) < (ℒ.x₁ s').length := fun s' => by rw [ℒ.len]; exact hj
        have h1 : ∀ s', W.cacheOf ℒ s' 2 j (co 6) = chiWrite ℒ ((ℒ.x₁ s').take (j + 1)) := fun s' =>
          hval2 _ (hGt _ (hG1 s') _ (hl s'))
        simp only [h1]
        by_cases he : (j : ℕ) + 1 = ℒ.m
        · have h2 : ∀ s', (ℒ.x₁ s').take (j + 1) = ℒ.x₁ s' := fun s' => by
            rw [he, ← ℒ.len s', List.take_length]
          rw [if_pos he]
          simp only [h2, chiWrite_x₁]
          have h3 : ∀ s', chi s' * (chi s' / 2) = 1 / 2 := fun s' => by
            rw [← mul_div_assoc, chi_sq]
          rw [Finset.sum_congr rfl fun s' _ => h3 s', Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast
          ring
        · have h2 : ∀ s', chiWrite ℒ ((ℒ.x₁ s').take (j + 1)) = 0 := fun s' =>
            chiWrite_zero ℒ (by rw [length_take' _ (hl s')]; exact he)
          rw [if_neg he]
          simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
      · have hne := take_ne_nil (ℒ.t_ne s.2) (n := (j : ℕ) + 1 - ℒ.m) (by omega)
        have hm : ℒ.x₁ s.1 ++ (ℒ.t s.2).take (j + 1 - ℒ.m) ∈ G := by
          rw [← ℒ.take_ge s.1 _ (not_lt.1 hj)]
          exact hGt _ hmem _ j.2
        rw [if_neg hj, if_neg (by omega), hR2 s.1 _ _ hne hm, hval2 _ hm]
        refine chiWrite_zero ℒ ?_
        rw [← ℒ.take_ge s.1 _ (not_lt.1 hj), length_take' _ j.2]
        omega
    conv_lhs => rw [hL2]
    refine hs2 _ _ _ (.inr (s, b)) ?_
    rw [hL2] at hsum
    have hat : ∑ j : Fin (ℒ.x₁ s.1 ++ ℒ.t s.2).length, (if (j : ℕ) + 1 = ℒ.m then side s.1 b / 2 else 0) =
        side s.1 b / 2 := sum_at (m_pos (ℒ := ℒ)) (x₂_length s).le _
    rw [Finset.sum_congr rfl fun j _ => hsum j, hat, hφ]
    show z (ℒ.x₂ s) (h (ℒ.x₂ s)) (((ℒ.x₂ s).length : ℝ)⁻¹ * (side s.1 b / 2)) = _
    rw [hz]
    exact (codeState_seven ..).symm
  have hX6 : ∀ p, W.state 6 p = W.state 3 p := fun p =>
    ((hL3 5 (by norm_num) _ _ _).trans (hL3 4 (by norm_num) _ _ _)).trans (hL3 3 le_rfl _ _ _)
  have hR6 : ∀ C q, W.cont ℒ.m C 6 q = W.cont ℒ.m C 3 q := fun C q =>
    ((hL3 5 (by norm_num) _ _ _).trans (hL3 4 (by norm_num) _ _ _)).trans (hL3 3 le_rfl _ _ _)
  have hdep : W.depth = 6 := by rw [hW]; rfl
  refine ⟨U, fun p hp => ?_, fun s b => ?_⟩
  · rw [← hW, CausalNet.response, hdep, hX6, hX3 p (hG ▸ mem_of_mem hP hp), hread, hTab]
    rfl
  · rw [← hW, CausalNet.readMix, hdep, hR6, hR3, hread, hTab]
    rfl

/-- The states do not depend on the output matrix. -/
theorem state_withOutput {L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (θ : Theta A O d L w)
    (U U' : O → Fin (d + 1) → ℝ) : ∀ k p,
      (transformer ε (withOutput θ U)).state k p = (transformer ε (withOutput θ U')).state k p := by
  have hl : (transformer ε (withOutput θ U)).layer = (transformer ε (withOutput θ U')).layer := rfl
  intro k
  induction k with
  | zero => exact fun p => rfl
  | succ k ih =>
    intro p
    show ((transformer ε (withOutput θ U)).layer k).step _ _ _ = _
    rw [ih, hl]
    simp only [ih]
    rfl

/-! ### The transformer with zero queries as a causal program -/

/-- The linear map of a message to the contribution of the head: the output matrix times the value matrix. -/
def headLin {w : ℕ} (p : BlockSlot d w → ℝ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  (Matrix.of (outMatrix p)).mulVecLin ∘ₗ (Matrix.of (valueMatrix p)).mulVecLin

/-- With zero queries the head writes the prefix mean of a linear image of the messages. -/
theorem attention_zero_lin {w n : ℕ} (p : BlockSlot d w → ℝ) (hq : queryKey p false = 0)
    (h : Fin (d + 1) → ℝ) (M : Fin n → Fin (d + 1) → ℝ) (δ : Fin n → ℤ) :
    attentionMap p h ((univ : Finset (Fin n)).val.map fun j => (M j, δ j)) =
      (n : ℝ)⁻¹ • ∑ j, headLin p (M j) := by
  rw [attention_zero p hq]
  funext i
  have h1 : ∀ j, headLin p (M j) i = ∑ c, outMatrix p i c * attnValue p (M j) c := fun j => rfl
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The local update of a block: the normalization, the SwiGLU part and the residual connection. -/
def localUpdate {w : ℕ} (ε : ℝ) (p : BlockSlot d w → ℝ) (z : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  z + swigluMap p (rmsNorm ε (normGain p true) 0 z)

/-- The program of the transformer: each block is a prefix average followed by a local update. -/
def programOf {L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (θ : Theta A O d L w) :
    CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O where
  depth := 2 * L
  embed := (transformer ε θ).embed
  layer k := if k % 2 = 0 then averageBlock fun x => if h : k / 2 < L then
      headLin (layerWeights θ ⟨k / 2, h⟩) ((transformer ε θ).layer (k / 2)|>.message x) else 0
    else updateBlock fun x => if h : k / 2 < L then localUpdate ε (layerWeights θ ⟨k / 2, h⟩) x else x
  readout := (transformer ε θ).readout

theorem programOf_isProgram {L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (θ : Theta A O d L w) :
    IsCausalProgram (programOf ε θ) := by
  intro k _
  by_cases hk : k % 2 = 0
  · exact Or.inr ⟨_, if_pos hk⟩
  · exact Or.inl ⟨_, if_neg hk⟩

theorem programOf_states {L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (θ : Theta A O d L w)
    (hq : ∀ l, queryKey (layerWeights θ l) false = 0) (ℒ : TwoPrefixes A) (s : Bool × Bool) :
    ∀ k ≤ L, (∀ p, (programOf ε θ).state (2 * k) p = (transformer ε θ).state k p) ∧
      ∀ p, (programOf ε θ).stateRem ℒ s (2 * k) p = (transformer ε θ).stateRem ℒ s k p := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun p => rfl, fun p => rfl⟩
  | succ k ih =>
    intro hk
    have hkL : k < L := hk
    obtain ⟨h1, h2⟩ := ih hkL.le
    obtain ⟨W, hW⟩ : ∃ W, W = programOf ε θ := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = transformer ε θ := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = headLin (layerWeights θ ⟨k, hkL⟩) := ⟨_, rfl⟩
    rw [← hW, ← hV] at h1 h2
    have he : W.layer (2 * k) = averageBlock fun x => g ((V.layer k).message x) := by
      have e1 : 2 * k % 2 = 0 := Nat.mul_mod_right 2 k
      have e2 : 2 * k / 2 = k := by omega
      rw [hW, hV, hg]
      show (if 2 * k % 2 = 0 then _ else _) = _
      rw [if_pos e1]
      have key : ∀ j, j = k → (fun x => if h : j < L then headLin (layerWeights θ ⟨j, h⟩)
          (((transformer ε θ).layer j).message x) else 0) =
          fun x => headLin (layerWeights θ ⟨k, hkL⟩) (((transformer ε θ).layer k).message x) := by
        intro j hj
        subst hj
        funext x
        exact dif_pos hkL
      exact congrArg averageBlock (key _ e2)
    have ho : W.layer (2 * k + 1) = updateBlock (localUpdate ε (layerWeights θ ⟨k, hkL⟩)) := by
      have e1 : ¬ (2 * k + 1) % 2 = 0 := by omega
      have e2 : (2 * k + 1) / 2 = k := by omega
      rw [hW]
      show (if (2 * k + 1) % 2 = 0 then _ else _) = _
      rw [if_neg e1]
      have key : ∀ j, j = k → (fun x => if h : j < L then localUpdate ε (layerWeights θ ⟨j, h⟩) x else x) =
          localUpdate ε (layerWeights θ ⟨k, hkL⟩) := by
        intro j hj
        subst hj
        funext x
        exact dif_pos hkL
      exact congrArg updateBlock (key _ e2)
    have hV' : ∀ x n (M : Fin n → Fin (d + 1) → ℝ), (V.layer k).step x n M =
        localUpdate ε (layerWeights θ ⟨k, hkL⟩) (x + (n : ℝ)⁻¹ • ∑ j, g (M j)) := by
      intro x n M
      have e1 : V.layer k = blockLayer ε (layerWeights θ ⟨k, hkL⟩) := by
        rw [hV]
        exact dif_pos hkL
      rw [e1, hg, ← attention_zero_lin _ (hq _) (rmsNorm ε (normGain (layerWeights θ ⟨k, hkL⟩) false) 0 x) M
        fun j => ((j : ℕ) : ℤ) - ((n : ℤ) - 1)]
      rfl
    have hgr : ∀ f : Bool × Bool → Fin (d + 1) → ℝ, removeChi (fun s' => g (f s')) s = g (removeChi f s) := by
      intro f
      simp only [removeChi, map_sub, map_smul, map_sum]
    have hn : ∀ p, W.state (2 * (k + 1)) p = V.state (k + 1) p := by
      intro p
      show (W.layer (2 * k + 1)).step ((W.layer (2 * k)).step (W.state (2 * k) p) p.length
        fun j => (W.layer (2 * k)).message (W.state (2 * k) (p.take (j + 1)))) p.length _ =
        (V.layer k).step (V.state k p) p.length _
      rw [ho, he, hV', h1]
      simp only [h1]
      rfl
    rw [← hW, ← hV]
    refine ⟨hn, fun p => ?_⟩
    by_cases hp : p.length ≤ ℒ.m
    · have e1 : W.stateRem ℒ s (2 * (k + 1)) p = W.state (2 * (k + 1)) p := if_pos hp
      have e2 : V.stateRem ℒ s (k + 1) p = V.state (k + 1) p := if_pos hp
      rw [e1, e2, hn]
    · have e1 : W.stateRem ℒ s (2 * (k + 1)) p = (W.layer (2 * k + 1)).step (W.stateRem ℒ s (2 * k + 1) p)
        p.length _ := if_neg hp
      have e2 : V.stateRem ℒ s (k + 1) p = (V.layer k).step (V.stateRem ℒ s k p) p.length _ := if_neg hp
      have e3 : W.stateRem ℒ s (2 * k + 1) p = (W.layer (2 * k)).step (W.stateRem ℒ s (2 * k) p)
        p.length _ := if_neg hp
      rw [e1, e2, e3, ho, he, hV', h2]
      show localUpdate _ _ (_ + _ • ∑ j, _) = _
      refine congrArg (fun S => localUpdate ε (layerWeights θ ⟨k, hkL⟩)
        (V.stateRem ℒ s k p + (p.length : ℝ)⁻¹ • S)) (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hj : (j : ℕ) + 1 ≤ ℒ.m
      · rw [if_pos hj, if_pos hj, ← hgr]
        simp only [h1]
        rfl
      · rw [if_neg hj, if_neg hj, h2]
        rfl

end Weights

end
end LTIntRelease.LTInt.Ch5
