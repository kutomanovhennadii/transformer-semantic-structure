/- Auxiliary lemmas for Section 2.8 of the paper. They are not statements of the paper; the
statements are in `Section08.lean`. -/
import LTIntRelease.Chapter02.Section08.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

/-- The relation of a word `b₁ ⋯ b_n` of base relations, when the relation of the base relation `b`
is given as the value `I (some b)` of a function on names (`none` is the unknown relation). -/
def wordRel {U B : Type*} (I : Option B → U → U → Prop) : List B → U → U → Prop
  | [] => Eq
  | b :: w => relComp (I (some b)) (wordRel I w)

/-- The relation of a word depends only on the relations of its letters. -/
theorem wordRel_congr {U B : Type*} (I I' : Option B → U → U → Prop) (w : List B)
    (h : ∀ b ∈ w, I (some b) = I' (some b)) : wordRel I w = wordRel I' w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [wordRel]
    rw [h b (by simp), ih (fun c hc => h c (by simp [hc]))]

/-- The relation of a word does not change under a renaming of the objects. -/
theorem wordRel_equiv {U U' B : Type*} (σ : U ≃ U') (I : Option B → U → U → Prop) (w : List B) :
    ∀ a b : U, wordRel (fun n x y => I n (σ.symm x) (σ.symm y)) w (σ a) (σ b) ↔
      wordRel I w a b := by
  induction w with
  | nil => exact fun a b => σ.apply_eq_iff_eq
  | cons c w ih =>
    intro a b
    constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨σ.symm x, by simpa using h1, (ih (σ.symm x) b).1 ?_⟩
      rw [σ.apply_symm_apply]
      exact h2
    · rintro ⟨x, h1, h2⟩
      exact ⟨σ x, by simpa using h1, (ih x b).2 h2⟩

/-- The formal expressions of the existing formalization: the words `Law B K` of base relations
with the composition of the relations of the letters. The names are `Option B`, where `none` is the
unknown relation of the world and `some b` is the base relation `b`; the names of a word are its
letters. -/
def lawExprs (B : Type*) (K : ℕ) : RelationExprs (Option B) where
  Expr := Law B K
  names l := {n | ∃ b ∈ l.val, n = some b}
  denote I l := wordRel I l.val
  denote_congr I I' l h := wordRel_congr I I' l.val (fun b hb => h (some b) ⟨b, hb, rfl⟩)
  denote_equiv σ I l := wordRel_equiv σ I l.val

/-- The relation that a world `W` assigns to a name: the unknown relation for `none`, the base
relation `b` for `some b`. -/
def worldNamed {U B : Type*} (W : World U B) : Option B → U → U → Prop
  | none => W.unknown
  | some b => W.base b

/-- The relation of a word through the relations of the world is `P01.wordDen`. -/
theorem wordRel_worldNamed {U B : Type*} (W : World U B) (w : List B) :
    wordRel (worldNamed W) w = wordDen W w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [wordRel, wordDen, ih, worldNamed]

/-- The concrete description of a law of the existing formalization (`P01.Law`, `P01.TrueLaw`) is
an instance of Definition 157: the name is the distinguished unknown relation of the world (`none`)
and the expression is a word of base relations whose denotation is their composition. -/
theorem trueLaw_iff_isTrue {U B : Type*} {K : ℕ} (W : World U B) (l : Law B K) :
    TrueLaw W l ↔
      LawDescription.IsTrue (L := lawExprs B K) (Obj := fun _ : World U B => U)
        (fun W => worldNamed W)
        ⟨none, l, by rintro ⟨b, -, h⟩; exact Option.noConfusion h⟩ W := by
  show W.unknown = wordDen W l.val ↔ W.unknown = wordRel (worldNamed W) l.val
  rw [wordRel_worldNamed]

end

end LTIntRelease.LTInt.Ch2
