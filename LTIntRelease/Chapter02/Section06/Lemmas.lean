/- Auxiliary lemmas for the proofs of Section 2.6 of the paper. They are not statements of the
paper; the statements are in `Section06.lean`. -/
import LTIntRelease.Chapter02.Section06.Definitions
import LTIntRelease.Chapter02.Revised.Graded

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section
universe u v w t z

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ### Definition 134 and Remark 142: the context of the paper is `P01.IsContext` up to `⊥` -/

theorem strictArgs_eq_none {I : Type*} {A : I → Type*} {x : ∀ i, Option (A i)} (i : I)
    (h : x i = none) : strictArgs x = none := by
  unfold strictArgs
  rw [dif_neg]
  intro hall
  have := hall i
  simp [h] at this

theorem strictArgs_some {I : Type*} {A : I → Type*} (a : ∀ i, A i) :
    strictArgs (fun i => some (a i)) = some a := by
  simp [strictArgs]

theorem fillArg_self {n : ℕ} {A : Fin n → Type*} (j : Fin n) (y : Option (A j))
    (side : ∀ i, j ≠ i → Option (A i)) : fillArg j y side j = y := by
  unfold fillArg
  exact dif_pos rfl

theorem fillArg_ne {n : ℕ} {A : Fin n → Type*} (j : Fin n) (y : Option (A j))
    (side : ∀ i, j ≠ i → Option (A i)) (i : Fin n) (h : j ≠ i) :
    fillArg j y side i = side i h := by
  unfold fillArg
  exact dif_neg h

theorem strictArgs_fillArg_none {n : ℕ} {A : Fin n → Type*} (j : Fin n)
    (side : ∀ i, j ≠ i → Option (A i)) :
    strictArgs (fillArg j (none : Option (A j)) side) = none :=
  strictArgs_eq_none j (fillArg_self j none side)

theorem strictArgs_fillArg_of_side_none {n : ℕ} {A : Fin n → Type*} (j : Fin n)
    (y : Option (A j)) (side : ∀ i, j ≠ i → Option (A i)) (i : Fin n) (h : j ≠ i)
    (hi : side i h = none) : strictArgs (fillArg j y side) = none :=
  strictArgs_eq_none i (by rw [fillArg_ne j y side i h]; exact hi)

theorem fillArg_some_eq {n : ℕ} {A : Fin n → Type*} (j : Fin n) (b : A j) (a : ∀ i, A i)
    (side : ∀ i, j ≠ i → Option (A i)) (hside : ∀ i (h : j ≠ i), side i h = some (a i)) :
    fillArg j (some b) side = fun i => some (replaceArg a j b i) := by
  funext i
  by_cases h : j = i
  · subst h
    rw [fillArg_self, replaceArg_same]
  · rw [fillArg_ne j _ side i h, hside i h, replaceArg_other a j i b h]

/-- The value of a context `app f j side inner`, unfolded. -/
theorem HoleExpr.eval_app {S : Signature.{u, v, w} Q C} {q r : Q} (f : S.Op r)
    (j : Fin (S.arity f)) (side : ∀ i, j ≠ i → ClosedExpr S (S.arg f i))
    (inner : HoleExpr S q (S.arg f j)) (x : Option (C q)) :
    (HoleExpr.app f j side inner).eval x =
      (strictArgs (fillArg (A := fun i => C (S.arg f i)) j (inner.eval x)
        (fun i h => (side i h).eval))).bind (S.run f) := rfl

/-- If all closed arguments of the operation are defined, the context `app f j side inner` is the
elementary context `P01.frame` applied to the value of `inner`. -/
theorem HoleExpr.eval_app_of_sides {S : Signature.{u, v, w} Q C} {q r : Q} (f : S.Op r)
    (j : Fin (S.arity f)) (side : ∀ i, j ≠ i → ClosedExpr S (S.arg f i))
    (inner : HoleExpr S q (S.arg f j)) (a : ∀ i, C (S.arg f i))
    (hside : ∀ i (h : j ≠ i), (side i h).eval = some (a i)) (x : Option (C q)) :
    (HoleExpr.app f j side inner).eval x = frame S f a j (inner.eval x) := by
  rw [HoleExpr.eval_app]
  generalize inner.eval x = y
  cases y with
  | none =>
    rw [strictArgs_fillArg_none]
    rfl
  | some b =>
    rw [fillArg_some_eq j b a _ hside, strictArgs_some]
    rfl

/-- The elementary context `f(a₁, …, -, …, a_m)` as an expression with a hole. -/
def elemExpr (S : Signature.{u, v, w} Q C) {r : Q} (f : S.Op r) (a : ∀ i, C (S.arg f i))
    (j : Fin (S.arity f)) : HoleExpr S (S.arg f j) r :=
  .app f j (fun i _ => .const (a i)) .hole

theorem elemExpr_eval (S : Signature.{u, v, w} Q C) {r : Q} (f : S.Op r)
    (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f)) (x : Option (C (S.arg f j))) :
    (elemExpr S f a j).eval x = frame S f a j x :=
  HoleExpr.eval_app_of_sides f j (fun i _ => .const (a i)) .hole a (fun _ _ => rfl) x

theorem isContext_elem (S : Signature.{u, v, w} Q C) {r : Q} (f : S.Op r)
    (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f)) : IsContext S (S.arg f j) r (frame S f a j) :=
  IsContext.cons f a j id (IsContext.ident r)

/-- Substitution of a context into the hole of another context. -/
def HoleExpr.comp {S : Signature.{u, v, w} Q C} {q r : Q} :
    ∀ {s : Q}, HoleExpr S r s → HoleExpr S q r → HoleExpr S q s
  | _, .hole, F => F
  | _, .app f j side inner, F => .app f j side (inner.comp F)

theorem HoleExpr.eval_comp {S : Signature.{u, v, w} Q C} {q r s : Q} (E : HoleExpr S r s)
    (F : HoleExpr S q r) (x : Option (C q)) : (E.comp F).eval x = E.eval (F.eval x) := by
  induction E with
  | hole => rfl
  | app f j side inner ih =>
    simp only [HoleExpr.comp, HoleExpr.eval_app, ih]

/-- Every composition of elementary contexts is an expression with a hole. -/
theorem exists_holeExpr_of_isContext (S : Signature.{u, v, w} Q C) {q r : Q}
    {D : Option (C q) → Option (C r)} (hD : IsContext S q r D) :
    ∃ E : HoleExpr S q r, E.eval = D := by
  induction hD with
  | ident q => exact ⟨.hole, rfl⟩
  | cons f a j D hD ih =>
    obtain ⟨E, rfl⟩ := ih
    refine ⟨E.comp (elemExpr S f a j), ?_⟩
    funext x
    rw [HoleExpr.eval_comp, elemExpr_eval]
    rfl

/-- Remark 142: the value of an expression with a hole is either identically `⊥` or a composition
of elementary contexts. -/
theorem holeExpr_eval_none_or_isContext (S : Signature.{u, v, w} Q C) {q r : Q}
    (D : HoleExpr S q r) : D.eval = (fun _ => none) ∨ IsContext S q r D.eval := by
  induction D with
  | hole => exact Or.inr (IsContext.ident q)
  | @app r f j side inner ih =>
    by_cases hall : ∀ i (h : j ≠ i), ((side i h).eval).isSome
    · by_cases hne : Nonempty (C (S.arg f j))
      · obtain ⟨c0⟩ := hne
        let a : ∀ i, C (S.arg f i) := fun i =>
          if h : j = i then h ▸ c0 else ((side i h).eval).get (hall i h)
        have hside : ∀ i (h : j ≠ i), (side i h).eval = some (a i) := by
          intro i h
          simp only [a, dif_neg h]
          exact (Option.some_get _).symm
        have heq : (HoleExpr.app f j side inner).eval =
            fun x => frame S f a j (inner.eval x) := by
          funext x
          exact HoleExpr.eval_app_of_sides f j side inner a hside x
        rcases ih with hn | hc
        · left
          rw [heq, hn]
          funext x
          rfl
        · right
          rw [heq]
          exact P01R.isContext_comp S hc (isContext_elem S f a j)
      · left
        funext x
        have hx : inner.eval x = none := by
          cases h : inner.eval x with
          | none => rfl
          | some b => exact absurd ⟨b⟩ hne
        rw [HoleExpr.eval_app, hx, strictArgs_fillArg_none]
        rfl
    · left
      obtain ⟨i, h, hi⟩ : ∃ i, ∃ h : j ≠ i, (side i h).eval = none := by
        by_contra hcon
        apply hall
        intro i h
        cases hh : (side i h).eval with
        | none => exact absurd ⟨i, h, hh⟩ hcon
        | some _ => rfl
      funext x
      rw [HoleExpr.eval_app, strictArgs_fillArg_of_side_none j _ _ i h hi]
      rfl

/-- Remark 142 and Definition 134: the contextual equivalence defined with the contexts of the
paper (expressions with one hole) is `P01.ContextEquiv`, the equivalence defined with the
compositions of elementary contexts. -/
theorem contextualEquiv_iff (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (q : Q)
    (a b : Option (C q)) : ContextualEquiv S O q a b ↔ ContextEquiv S O q a b := by
  constructor
  · intro h r D hD
    obtain ⟨E, rfl⟩ := exists_holeExpr_of_isContext S hD
    exact h r E
  · intro h r E
    rcases holeExpr_eval_none_or_isContext S E with hn | hc
    · rw [hn]
    · exact h r _ hc

/-- The induced operation does not depend on representatives: on classes of the elements `a i` it
gives the class of the result of the operation on `a`. -/
theorem classOp_classOf (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    (f : S.Op q) (a : ∀ i, C (S.arg f i)) :
    classOp S O f (fun i => classOf S O _ (a i)) = (S.run f a).map (classOf S O q) :=
  quotient_operation_wellDefined S O f _ a
    (fun i => Quotient.exact (Quotient.out_eq (classOf S O _ (a i))))

/-- The induced observation does not depend on the representative. -/
theorem classObs_classOf (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (q : Q)
    (a : C q) : classObs S O q (classOf S O q a) = O q a := by
  have h : ContextEquiv S O q (some (classOf S O q a).out) (some a) :=
    Quotient.exact (Quotient.out_eq (classOf S O q a))
  have h' := contextEquiv_observe S O h
  simpa [classObs] using h'

/-- Contextual equivalence of the results of a constructor on equivalent arguments, in the form
`LiftRel`: both undefined, or both defined and equivalent. -/
theorem liftRel_run (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    (f : S.Op q) (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, ContextEquiv S O _ (some (a i)) (some (b i))) :
    LiftRel (fun x y : C q => ContextEquiv S O q (some x) (some y)) (S.run f a) (S.run f b) := by
  have he := contextEquiv_strong S O f a b h
  have hd := contextEquiv_defined S O he
  cases ha : S.run f a with
  | none =>
    cases hb : S.run f b with
    | none => trivial
    | some y => simp [ha, hb] at hd
  | some x =>
    cases hb : S.run f b with
    | none => simp [ha, hb] at hd
    | some y => simpa [ha, hb] using he

/-- Contextual equivalence is contained in the kernel of the observations. -/
theorem contextEquiv_containedInKernel (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) :
    ContainedInKernel O (fun q a b => ContextEquiv S O q (some a) (some b)) := by
  intro q a b h
  have h' := contextEquiv_observe S O h
  simpa using h'

/-- A function constant on the fibres of `h` factors through the classes; any two factorizations
agree on the image of `h`. -/
theorem factor_unique (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q} {H : Type z}
    (h : C q → H)
    (g g' : Set.range h → Quotient (contextEquiv_setoid S O q))
    (hg : ∀ a, g ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a)
    (hg' : ∀ a, g' ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a) : g = g' := by
  funext y
  rcases y with ⟨y, ⟨a, rfl⟩⟩
  exact (hg a).trans (hg' a).symm

/-- A factorization through the image of `h` gives the kernel condition. -/
theorem kernel_of_factor (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q} {H : Type z}
    (h : C q → H) (g : Set.range h → Quotient (contextEquiv_setoid S O q))
    (hg : ∀ a, g ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a) :
    ∀ a b, h a = h b → ContextEquiv S O q (some a) (some b) := by
  intro a b hab
  have hab' : classOf S O q a = classOf S O q b := by
    rw [← hg a, ← hg b]
    exact congrArg g (Subtype.ext hab)
  exact Quotient.exact hab'

/-- The kernel condition gives a factorization through the image of `h`. -/
theorem factor_of_kernel (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q} {H : Type z}
    (h : C q → H) (hs : ∀ a b, h a = h b → ContextEquiv S O q (some a) (some b)) :
    ∃ g : Set.range h → Quotient (contextEquiv_setoid S O q),
      ∀ a, g ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a := by
  obtain ⟨g, hg, -⟩ := (sufficient_factor_exists_unique S O h).mp hs
  exact ⟨g, hg⟩

/-- The kernel condition is equivalent to the observations being determined by `h`. -/
theorem determined_iff_kernel (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    {H : Type z} (h : C q → H) :
    ObservationsDetermined S O h ↔
      ∀ a b, h a = h b → ContextEquiv S O q (some a) (some b) := by
  classical
  constructor
  · intro hd a b hab r D hD
    obtain ⟨φ, hφ⟩ := hd r D hD
    rw [hφ a, hφ b, hab]
  · intro hk r D hD
    refine ⟨fun y => if hy : ∃ a, h a = y then (D (some (Classical.choose hy))).map (O r)
      else none, ?_⟩
    intro a
    have hy : ∃ a', h a' = h a := ⟨a, rfl⟩
    beta_reduce
    rw [dif_pos hy]
    exact hk _ _ (Classical.choose_spec hy).symm r D hD

end

end LTIntRelease.LTInt.Ch2
