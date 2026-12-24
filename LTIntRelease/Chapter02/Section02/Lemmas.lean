/- Helper lemmas of Section 2.2 of the paper. The numbered results are in `Section02.lean`. -/
import LTIntRelease.Chapter02.Section02.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v w

variable {Q : Type u}

/-- `Inst(P)` is the projection of the graph `G(P)` onto the result (Definition 105). -/
theorem ConstructiveScheme.inst_eq_instances {S : LangSignature.{u, v, w} Q} {q : Q}
    (P : ConstructiveScheme S q) : P.inst = P.toScheme.instances := by
  ext s
  constructor
  · rintro ⟨u, hu, hs⟩
    exact ⟨u, hu, hs⟩
  · rintro ⟨u, hu, hs⟩
    exact ⟨u, hu, hs⟩

/-- Substitution lemma for expressions: if `t x` has the value `u x` at `v` for all `x`, then
the substituted expression at `v` has the value of the original expression at `u`. -/
theorem SchemeExpr.eval_subst {S : LangSignature.{u, v, w} Q} {X Y : Type v} {tx : X → Q}
    {ty : Y → Q} (t : ∀ x, SchemeExpr S ty (tx x)) (v : Valuation S ty) (u : Valuation S tx)
    (hu : ∀ x, (t x).eval v = some (u x)) :
    ∀ {q : Q} (e : SchemeExpr S tx q), (e.subst t).eval v = e.eval u
  | _, .var x => by
    simp only [SchemeExpr.subst, SchemeExpr.eval]
    exact hu x
  | _, .gen g => rfl
  | _, .app f args => by
    have ih : ∀ i, ((args i).subst t).eval v = (args i).eval u :=
      fun i => SchemeExpr.eval_subst t v u hu (args i)
    simp only [SchemeExpr.subst, SchemeExpr.eval, ih]

/-- The application of a substituted scheme: it has the value `s` at `v` exactly when all
constraints `Hx x` hold at `v` and some assignment `u`, equal to the values of all `t x` at `v`,
lies in `H` and gives `e(u) = s`. -/
theorem ConstructiveScheme.app_substitute_iff {S : LangSignature.{u, v, w} Q} {q : Q}
    (P : ConstructiveScheme S q) {Y : Type v} (hY : Finite Y) (ty : Y → Q)
    (t : ∀ x : P.X, SchemeExpr S ty (P.ty x)) (Hx : P.X → Set (Valuation S ty))
    (v : Valuation S ty) (s : S.C q) :
    (P.substitute hY ty t Hx).toScheme.app v = some s ↔
      (∀ x, v ∈ Hx x) ∧ ∃ u : Valuation S P.ty,
        (∀ x, (t x).eval v = some (u x)) ∧ u ∈ P.H ∧ P.e.eval u = some s := by
  rw [P01.scheme_application]
  change (v ∈ (P.substitute hY ty t Hx).H ∧ (P.e.subst t).eval v = some s) ↔ _
  constructor
  · rintro ⟨⟨hH, u, huH, hu⟩, hs⟩
    refine ⟨hH, u, hu, huH, ?_⟩
    rw [← SchemeExpr.eval_subst t v u hu P.e]
    exact hs
  · rintro ⟨hH, u, hu, huH, hs⟩
    refine ⟨⟨hH, u, huH, hu⟩, ?_⟩
    rw [SchemeExpr.eval_subst t v u hu P.e]
    exact hs

end LTIntRelease.LTInt.Ch2
