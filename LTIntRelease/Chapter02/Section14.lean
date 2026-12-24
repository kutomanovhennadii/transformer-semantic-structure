/- Chapter 2, Section 2.14 of the paper: "Stability of Observation Classes".
Lemma 203. The section has no numbered definition. -/
import LTIntRelease.Chapter02.Section14.Lemmas

namespace LTIntRelease.LTInt.Ch2
open P01R
noncomputable section

/-! ### Lemma 203. Stability of observation classes -/

/-- Lemma 203. Let `p` and `q` be systems of laws on a finite outcome set, indexed by objects `a`
and contexts `c`, with `TV (q a c) (p a c) ≤ ε`. Then the distances `d(a, b) = max_c TV (p a c) (p b c)`
and `d_Q(a, b)` for `q` differ by at most `2 ε`; the equivalence classes of `d = 0` are recovered by
thresholding `d_Q` at any `t ∈ (2 ε, m - 2 ε)` whenever `4 ε < m`; and the threshold is sharp.
The laws `p`, `q` are not required to be normalized in items 1 and 2 (the paper's case is an
instance), and `m` is any positive lower bound of `d` on the nonequivalent pairs (the paper's
minimum is an instance); in item 3 the sharpness is shown for every `m` in `(0, 1]`, on three outcomes (the paper does not fix
the number of outcomes). -/
theorem observation_class_stability {A Cc Out : Type*} [Finite A] [Fintype Cc] [Nonempty Cc]
    [Fintype Out] (p q : A → Cc → Out → ℝ) {ε : ℝ}
    (hε : ∀ a c, tvO (q a c) (p a c) ≤ ε) :
    -- 1. the distances differ by at most `2 ε`
    (∀ a b, |dmax q a b - dmax p a b| ≤ 2 * ε) ∧
    -- 2. thresholding `d_Q` recovers the equivalence relation `∼`
    (∀ r : A → A → Prop, Equivalence r → (∀ a b, r a b ↔ dmax p a b = 0) →
      ∀ m : ℝ, 0 < m → (∀ a b, ¬ r a b → m ≤ dmax p a b) → 4 * ε < m →
        ∀ t : ℝ, 2 * ε < t → t < m - 2 * ε → ∀ a b, r a b ↔ dmax q a b < t) ∧
    -- 3. the threshold is exact: at `ε = m / 4` two systems with the same gap `m` and different
    --    partitions lie within `ε` of one system `q`, so no rule that uses only `q` recovers the partition
    (∀ m : ℝ, 0 < m → m ≤ 1 →
      ∃ p p' q : Fin 3 → Unit → Fin 3 → ℝ,
        (∀ a c, IsLawOn (p a c)) ∧ (∀ a c, IsLawOn (p' a c)) ∧ (∀ a c, IsLawOn (q a c)) ∧
        (∀ a c, tvO (q a c) (p a c) ≤ m / 4) ∧ (∀ a c, tvO (q a c) (p' a c) ≤ m / 4) ∧
        ∃ r r' : Fin 3 → Fin 3 → Prop, Equivalence r ∧ Equivalence r' ∧
          (∀ a b, r a b ↔ dmax p a b = 0) ∧ (∀ a b, r' a b ↔ dmax p' a b = 0) ∧
          ((∃ a b, ¬ r a b ∧ dmax p a b = m) ∧ ∀ a b, ¬ r a b → m ≤ dmax p a b) ∧
          ((∃ a b, ¬ r' a b ∧ dmax p' a b = m) ∧ ∀ a b, ¬ r' a b → m ≤ dmax p' a b) ∧
          r ≠ r' ∧
          ∀ rule : (Fin 3 → Unit → Fin 3 → ℝ) → Fin 3 → Fin 3 → Prop,
            ¬ ((∀ a b, rule q a b ↔ r a b) ∧ (∀ a b, rule q a b ↔ r' a b))) := by
  refine ⟨fun a b => dmax_close p q hε a b, ?_, ?_⟩
  · intro r _ hr m _ hm h4 t ht1 ht2 a b
    exact classes_recovered p q r hε hr hm ht1 ht2 a b
  · intro m hm0 hm
    obtain ⟨p, p', q, hp, hp', hq, h1, h2, r, r', e, e', hr, hr', g, g', hne⟩ :=
      sharpness_witness m hm0 hm
    refine ⟨p, p', q, hp, hp', hq, h1, h2, r, r', e, e', hr, hr', g, g', hne, ?_⟩
    intro rule ⟨h, h'⟩
    apply hne
    funext a b
    exact propext ((h a b).symm.trans (h' a b))

end

end LTIntRelease.LTInt.Ch2
