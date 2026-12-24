/- Language and semantic patterns.
In the paper: Section 2.17; Appendix B.5.
Related paper statements: Proposition 236, Lemma 809. -/
import Mathlib

/- Unique parsing of postfix notation. Symbols have arity ar : α → ℕ. A term is a string t₁ ⋯ t_m σ with m = ar σ and terms t₁,…,t_m. Arguments are indexed by Fin (ar σ). The parse tree is a derivation Deriv, a type rather than a proposition, so its uniqueness is expressed as Subsingleton (Deriv ar z). -/

namespace LTIntRelease.LTInt.P01R

universe u

section Postfix

variable {α : Type u} (ar : α → ℕ)

/- A postfix term is t₁ ⋯ t_m σ with term arguments t_i and m = ar σ. -/

inductive IsTerm : List α → Prop
  | mk (σ : α) (ts : Fin (ar σ) → List α) (h : ∀ i, IsTerm (ts i)) :
      IsTerm ((List.ofFn ts).flatten ++ [σ])

/- A term's derivation is its parse tree. -/

inductive Deriv : List α → Type u
  | mk (σ : α) (ts : Fin (ar σ) → List α) (ds : ∀ i, Deriv (ts i)) :
      Deriv ((List.ofFn ts).flatten ++ [σ])

/- String weight W(z) = Σ_i (1 − ar z_i). -/

def wt : List α → ℤ
  | [] => 0
  | s :: z => (1 - (ar s : ℤ)) + wt z

theorem wt_append (a b : List α) : wt ar (a ++ b) = wt ar a + wt ar b := by
  induction a with
  | nil => simp [wt]
  | cons s a ih =>
    simp only [List.cons_append, wt, ih]
    ring

theorem wt_singleton (σ : α) : wt ar [σ] = 1 - (ar σ : ℤ) := by
  simp [wt]

/- The weight of a concatenation of unit-weight strings is their number. -/

theorem wt_flatten_of_one {L : List (List α)} (h : ∀ t ∈ L, wt ar t = 1) :
    wt ar L.flatten = L.length := by
  induction L with
  | nil => simp [wt]
  | cons t L ih =>
    rw [List.flatten_cons, wt_append, h t (by simp), ih (fun t' ht' => h t' (by simp [ht']))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/- A nonempty prefix of a concatenation of terms has weight at least one. -/

theorem wt_prefix_flatten {L : List (List α)}
    (h : ∀ t ∈ L, wt ar t = 1 ∧ ∀ z w, z ++ w = t → z ≠ [] → 1 ≤ wt ar z) :
    ∀ z w, z ++ w = L.flatten → z ≠ [] → 1 ≤ wt ar z := by
  induction L with
  | nil =>
    intro z w hzw hz
    simp only [List.flatten_nil, List.append_eq_nil_iff] at hzw
    exact absurd hzw.1 hz
  | cons t L ih =>
    intro z w hzw hz
    have ht := h t (by simp)
    have hL : ∀ t' ∈ L, wt ar t' = 1 ∧ ∀ z w, z ++ w = t' → z ≠ [] → 1 ≤ wt ar z :=
      fun t' ht' => h t' (by simp [ht'])
    rw [List.flatten_cons] at hzw
    rcases List.append_eq_append_iff.mp hzw with ⟨as, h1, -⟩ | ⟨bs, h1, h2⟩
    · exact ht.2 z as h1.symm hz
    · rw [h1, wt_append, ht.1]
      by_cases hbs : bs = []
      · rw [hbs]
        simp [wt]
      · have := ih hL bs w h2.symm hbs
        linarith

/- W(t) = 1 for every term t, and W(z) ≥ 1 for every nonempty prefix z of a term. -/

/- Paper: Lemma 809 "Unique readability of postfix notation" (Appendix B.5). -/
theorem term_weight {t : List α} (ht : IsTerm ar t) :
    wt ar t = 1 ∧ ∀ z w, z ++ w = t → z ≠ [] → 1 ≤ wt ar z := by
  induction ht with
  | mk σ ts _ ih =>
    have hL : ∀ t ∈ List.ofFn ts, wt ar t = 1 ∧ ∀ z w, z ++ w = t → z ≠ [] → 1 ≤ wt ar z := by
      intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact ih i
    have hw1 : wt ar (List.ofFn ts).flatten = ar σ := by
      rw [wt_flatten_of_one ar (fun t ht => (hL t ht).1), List.length_ofFn]
    refine ⟨?_, fun z w hzw hz => ?_⟩
    · rw [wt_append, hw1, wt_singleton]
      ring
    · rcases List.append_eq_append_iff.mp hzw with ⟨as, h1, -⟩ | ⟨bs, h1, h2⟩
      · exact wt_prefix_flatten ar hL z as h1.symm hz
      · rcases bs with _ | ⟨b, bs'⟩
        · rw [List.append_nil] at h1
          subst h1
          rw [hw1]
          have hne : List.ofFn ts ≠ [] := by
            intro he
            rw [he] at hz
            exact hz rfl
          have hpos : 1 ≤ ar σ := by
            rcases Nat.eq_zero_or_pos (ar σ) with h0 | h0
            · exact absurd (List.length_eq_zero_iff.mp (by rw [List.length_ofFn]; exact h0)) hne
            · exact h0
          exact_mod_cast hpos
        · rw [List.cons_append] at h2
          obtain ⟨rfl, h3⟩ := List.cons.inj h2
          have hbs' : bs' = [] := (List.nil_eq_append_iff.mp h3).1
          subst hbs'
          rw [h1, wt_append, hw1, wt_singleton]
          linarith

/- A nullary symbol is a term. -/

theorem isTerm_of_ar_zero {σ : α} (h0 : ar σ = 0) : IsTerm ar [σ] := by
  have h := IsTerm.mk (ar := ar) σ (fun _ => []) (fun i => absurd i.isLt (by omega))
  have hnil : (List.ofFn (fun _ : Fin (ar σ) => ([] : List α))).flatten = [] :=
    List.flatten_eq_nil_iff.mpr (fun l hl => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      rfl)
  rw [hnil, List.nil_append] at h
  exact h

/- A term is nonempty. -/

theorem IsTerm.ne_nil {t : List α} (ht : IsTerm ar t) : t ≠ [] := by
  cases ht with
  | mk σ ts _ => simp

/- No term is a proper suffix of another term. -/

/- Paper: Lemma 809 "Unique readability of postfix notation" (Appendix B.5). -/
theorem term_not_proper_suffix {t t' z : List α} (ht : IsTerm ar t) (ht' : IsTerm ar t')
    (h : t = z ++ t') : z = [] := by
  by_contra hz
  have h1 := (term_weight ar ht).1
  have h2 := (term_weight ar ht').1
  have h3 := (term_weight ar ht).2 z t' h.symm hz
  rw [h, wt_append, h2] at h1
  linarith

/- A concatenation of terms has a unique partition into terms. -/

/- Paper: Lemma 809 "Unique readability of postfix notation" (Appendix B.5). -/
theorem terms_flatten_inj {L L' : List (List α)} (hL : ∀ t ∈ L, IsTerm ar t)
    (hL' : ∀ t ∈ L', IsTerm ar t) (h : L.flatten = L'.flatten) : L = L' := by
  induction L using List.reverseRecOn generalizing L' with
  | nil =>
    rcases L' with _ | ⟨t', L''⟩
    · rfl
    · exfalso
      have h0 : (t' :: L'').flatten = [] := h.symm
      rw [List.flatten_cons] at h0
      exact IsTerm.ne_nil ar (hL' t' (by simp)) (List.append_eq_nil_iff.mp h0).1
  | append_singleton L₀ t ih =>
    rcases List.eq_nil_or_concat L' with hL'0 | ⟨L₁, b, hL'1⟩
    · exfalso
      subst hL'0
      rw [List.flatten_concat] at h
      exact IsTerm.ne_nil ar (hL t (by simp)) (List.append_eq_nil_iff.mp h).2
    · subst hL'1
      simp only [List.concat_eq_append] at hL' h ⊢
      rw [List.flatten_concat, List.flatten_concat] at h
      have ht : IsTerm ar t := hL t (by simp)
      have hb : IsTerm ar b := hL' b (by simp)
      have hL0 : ∀ t' ∈ L₀, IsTerm ar t' := fun t' ht' => hL t' (by simp [ht'])
      have hL1 : ∀ t' ∈ L₁, IsTerm ar t' := fun t' ht' => hL' t' (by simp [ht'])
      rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
      · have has : as = [] := term_not_proper_suffix ar ht hb h2
        subst has
        rw [List.append_nil] at h1
        rw [List.nil_append] at h2
        rw [ih hL0 hL1 h1.symm, h2]
      · have hbs : bs = [] := term_not_proper_suffix ar hb ht h2
        subst hbs
        rw [List.append_nil] at h1
        rw [List.nil_append] at h2
        rw [ih hL0 hL1 h1, h2]

/- Every term has a unique expression t₁ ⋯ t_m σ with term arguments t₁,…,t_m. -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17);
   Lemma 809 "Unique readability of postfix notation" (Appendix B.5). -/
theorem term_decomp_unique {σ σ' : α} {ts : Fin (ar σ) → List α} {ts' : Fin (ar σ') → List α}
    (hts : ∀ i, IsTerm ar (ts i)) (hts' : ∀ i, IsTerm ar (ts' i))
    (h : (List.ofFn ts).flatten ++ [σ] = (List.ofFn ts').flatten ++ [σ']) :
    σ = σ' ∧ List.ofFn ts = List.ofFn ts' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  have hσ : σ = σ' := by simpa using h2
  refine ⟨hσ, terms_flatten_inj ar ?_ ?_ h1⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hts i
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hts' i

/- A string admitting a derivation is a term. -/

theorem Deriv.isTerm {z : List α} (d : Deriv ar z) : IsTerm ar z := by
  induction d with
  | mk σ ts _ ih => exact IsTerm.mk σ ts ih

theorem deriv_heq {z : List α} (d : Deriv ar z) :
    ∀ {z' : List α} (d' : Deriv ar z'), z = z' → HEq d d' := by
  induction d with
  | mk σ ts ds ih =>
    intro z' d' hz
    cases d' with
    | mk σ' ts' ds' =>
      obtain ⟨hσ, hts⟩ := term_decomp_unique ar (fun i => Deriv.isTerm ar (ds i))
        (fun i => Deriv.isTerm ar (ds' i)) hz
      subst hσ
      have hts2 : ts = ts' := List.ofFn_injective hts
      subst hts2
      have hds : ds = ds' := funext (fun i => eq_of_heq (ih i (ds' i) rfl))
      subst hds
      rfl

instance instSubsingletonDeriv (z : List α) : Subsingleton (Deriv ar z) :=
  ⟨fun d d' => eq_of_heq (deriv_heq ar d d' rfl)⟩

/- Every term has a unique parse tree. -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17);
   Lemma 809 "Unique readability of postfix notation" (Appendix B.5). -/
theorem deriv_unique (z : List α) : Subsingleton (Deriv ar z) := inferInstance

/- Terms are exactly the strings admitting parse trees. -/

/- Paper: Lemma 809 "Unique readability of postfix notation" (Appendix B.5). -/
theorem isTerm_iff_nonempty_deriv {z : List α} : IsTerm ar z ↔ Nonempty (Deriv ar z) := by
  constructor
  · intro h
    induction h with
    | mk σ ts _ ih => exact ⟨Deriv.mk σ ts (fun i => Classical.choice (ih i))⟩
  · rintro ⟨d⟩
    exact Deriv.isTerm ar d

end Postfix

end LTIntRelease.LTInt.P01R

