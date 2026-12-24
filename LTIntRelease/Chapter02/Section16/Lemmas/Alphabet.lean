/- Chapter 2, Section 2.16: the alphabet of the paper. The string of a rule tree over the alphabet of
the paper (`Tok.word` of the terminals) determines the string of terminals of `P01.Tok`. -/
import LTIntRelease.Chapter02.Section16.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

section Alphabet
variable {U B : Type}

/-- Definition 216. The terminal `x` may follow the terminal `p` (`none` at the beginning of a string)
in the string of a rule tree: the terminal `iz` stands only after `someWord` or `someOblique`, the
terminal `ot` stands only after a relation name, `someOblique` only after `sWord`, and `someWord` never
after `sWord`. -/
def tokGood : Option (Tok U B) → Tok U B → Prop
  | p, .iz => p = some .someWord ∨ p = some .someOblique
  | p, .ot => p ≠ some .someWord ∧ p ≠ some .someOblique
  | p, .someOblique => p = some .sWord
  | p, .someWord => p ≠ some .sWord
  | _, _ => True

/-- Every terminal of a string follows its predecessor in the sense of `tokGood`, the first one follows
`p`. -/
def GoodFrom : Option (Tok U B) → List (Tok U B) → Prop
  | _, [] => True
  | p, x :: xs => tokGood p x ∧ GoodFrom (some x) xs

/-- The last terminal of a string that follows `p`, or `p` for the empty string. -/
def lastFrom : Option (Tok U B) → List (Tok U B) → Option (Tok U B)
  | p, [] => p
  | _, x :: xs => lastFrom (some x) xs

theorem lastFrom_append (p : Option (Tok U B)) (xs ys : List (Tok U B)) :
    lastFrom p (xs ++ ys) = lastFrom (lastFrom p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih (some x)

theorem goodFrom_append (p : Option (Tok U B)) (xs ys : List (Tok U B)) :
    GoodFrom p (xs ++ ys) ↔ GoodFrom p xs ∧ GoodFrom (lastFrom p xs) ys := by
  induction xs generalizing p with
  | nil => simp [GoodFrom, lastFrom]
  | cons x xs ih => simp [GoodFrom, lastFrom, ih, and_assoc]

theorem tok_word_cases (x : Tok U B) :
    Tok.word x = x ∨ (x = .iz ∧ Tok.word x = .ot) ∨ (x = .someOblique ∧ Tok.word x = .someWord) := by
  cases x <;> simp [Tok.word]

theorem tokGood_iz_ot {p : Option (Tok U B)} (h1 : tokGood p .iz) (h2 : tokGood p .ot) : False := by
  have h1' : p = some .someWord ∨ p = some .someOblique := h1
  have h2' : p ≠ some .someWord ∧ p ≠ some .someOblique := h2
  rcases h1' with h | h
  · exact h2'.1 h
  · exact h2'.2 h

theorem tokGood_oblique_word {p : Option (Tok U B)} (h1 : tokGood p .someOblique)
    (h2 : tokGood p .someWord) : False := by
  have h1' : p = some .sWord := h1
  have h2' : p ≠ some .sWord := h2
  exact h2' h1'

theorem tokGood_inj {p : Option (Tok U B)} {x y : Tok U B} (hx : tokGood p x) (hy : tokGood p y)
    (h : Tok.word x = Tok.word y) : x = y := by
  rcases tok_word_cases x with h1 | ⟨hx1, h1⟩ | ⟨hx1, h1⟩ <;>
    rcases tok_word_cases y with h2 | ⟨hy1, h2⟩ | ⟨hy1, h2⟩
  · exact (h1.symm.trans h).trans h2
  · have hx2 : x = .ot := h1.symm.trans (h.trans h2)
    subst hx2
    subst hy1
    exact (tokGood_iz_ot hy hx).elim
  · have hx2 : x = .someWord := h1.symm.trans (h.trans h2)
    subst hx2
    subst hy1
    exact (tokGood_oblique_word hy hx).elim
  · have hy2 : y = .ot := h2.symm.trans (h.symm.trans h1)
    subst hy2
    subst hx1
    exact (tokGood_iz_ot hx hy).elim
  · exact hx1.trans hy1.symm
  · exact absurd (h1.symm.trans (h.trans h2)) (by intro e; cases e)
  · have hy2 : y = .someWord := h2.symm.trans (h.symm.trans h1)
    subst hy2
    subst hx1
    exact (tokGood_oblique_word hx hy).elim
  · exact absurd (h1.symm.trans (h.trans h2)) (by intro e; cases e)
  · exact hx1.trans hy1.symm

/-- Every rule tree reads off a string whose terminals follow each other in the sense of `tokGood`,
if the string is preceded by a terminal other than `sWord`. -/
theorem goodFrom_yield {q : Cat} (t : RuleTree U B q) :
    ∀ p : Option (Tok U B), p ≠ some .sWord → GoodFrom p t.yield := by
  induction t with
  | npNext positive b t ihb iht =>
    intro p hp
    cases b with
    | base b' =>
      cases positive <;>
        simp [RuleTree.yield, GoodFrom, tokGood, goodFrom_append, lastFrom_append, lastFrom, hp, iht]
  | propLong reverse t r t' iht ihr iht' =>
    intro p hp
    cases reverse <;>
      simp [RuleTree.yield, GoodFrom, tokGood, goodFrom_append, lastFrom_append, lastFrom, hp, iht,
        ihr, iht']
  | propShort reverse a b iha ihb =>
    intro p hp
    cases reverse <;>
      simp [RuleTree.yield, GoodFrom, tokGood, goodFrom_append, lastFrom_append, lastFrom, hp, iha,
        ihb]
  | _ =>
    all_goals
      intro p hp
      simp [RuleTree.yield, GoodFrom, tokGood, goodFrom_append, lastFrom_append, lastFrom, hp, *]

theorem map_word_injective_of_goodFrom : ∀ (xs ys : List (Tok U B)) (p : Option (Tok U B)),
    GoodFrom p xs → GoodFrom p ys → xs.map Tok.word = ys.map Tok.word → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, p, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hxy : x = y := tokGood_inj hx.1 hy.1 h.1
    subst hxy
    rw [map_word_injective_of_goodFrom xs ys (some x) hx.2 hy.2 h.2]

/-- Definition 216. The string of a rule tree over the alphabet of the paper determines the string of
its terminals: two rule trees, of any types, that read off the same string of words of the paper read
off the same string of terminals of `P01.Tok`. -/
theorem yield_word_injective {q q' : Cat} (t : RuleTree U B q) (t' : RuleTree U B q')
    (h : t.yield.map Tok.word = t'.yield.map Tok.word) : t.yield = t'.yield :=
  map_word_injective_of_goodFrom _ _ none (goodFrom_yield t none (by simp))
    (goodFrom_yield t' none (by simp)) h

/-- A rule tree whose string of words of the paper is that of a string `x` with a tree `t` reads off
the same terminals as `t`. -/
theorem yield_eq_of_map_word {q : Cat} (t' t : RuleTree U B q) {x : List (Tok U B)}
    (hx : t.yield = x) (h : t'.yield.map Tok.word = x.map Tok.word) : t'.yield = x := by
  rw [← hx] at h ⊢
  exact yield_word_injective t' t h

end Alphabet

end

end LTIntRelease.LTInt.Ch2
