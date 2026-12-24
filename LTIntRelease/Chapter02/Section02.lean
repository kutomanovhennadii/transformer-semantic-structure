/- Chapter 2, Section 2.2 of the paper: "Pattern, Its Invariants, and Instances".
Definitions 101, 103, 105; Lemma 107. -/
import LTIntRelease.Chapter02.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch2
universe u v w

variable {Q : Type u}

/-! ### Definition 101. Pattern -/

/- Definition 101: `SchemeExpr`, `Valuation`, `SchemeExpr.eval`, `ConstructiveScheme`,
`ConstructiveScheme.inst`, `PatternScheme`, `PatternScheme.inst`, `PatternScheme.Realizable`,
`Pattern` and `Pattern.inst` in `Section02/Definitions.lean`. -/

/-! ### Definition 103. Invariance of a pattern -/

/- Definition 103: `Pattern.InvariantUnder` in `Section02/Definitions.lean`. -/

/-! ### Definition 105. Parameterized scheme -/

/- Definition 105: `ConstructiveScheme.toScheme` (with `P01.Scheme.graph` and
`P01.Scheme.instances`) in `Section02/Definitions.lean`. -/

/-! ### Lemma 107. Joint substitution into a scheme -/

/-- Lemma 107. Substituting typed expressions `t x` with constraints `Hx x` into a
parameterized scheme `P = (e, H)`. The substitution is defined at `v` exactly when all
conditions `Hx x` hold, all `t x (v)` are defined, the assignment `u = (t x (v))` belongs to `H`
and `e(u)` is defined; when it is defined, its result equals `e(u)`. -/
theorem joint_substitution {S : LangSignature.{u, v, w} Q} {q : Q} (P : ConstructiveScheme S q)
    {Y : Type v} (hY : Finite Y) (ty : Y → Q) (t : ∀ x : P.X, SchemeExpr S ty (P.ty x))
    (Hx : P.X → Set (Valuation S ty)) :
    -- 1. the substitution is defined exactly under the four conditions
    (∀ v : Valuation S ty, ((P.substitute hY ty t Hx).toScheme.app v).isSome ↔
      (∀ x, v ∈ Hx x) ∧ ∃ u : Valuation S P.ty, (∀ x, (t x).eval v = some (u x)) ∧
        u ∈ P.H ∧ (P.e.eval u).isSome) ∧
    -- 2. when it is defined, the result equals `e(u)`
    (∀ (v : Valuation S ty) (u : Valuation S P.ty), (∀ x, (t x).eval v = some (u x)) →
      ((P.substitute hY ty t Hx).toScheme.app v).isSome →
        (P.substitute hY ty t Hx).toScheme.app v = P.e.eval u) := by
  refine ⟨?_, ?_⟩
  · intro v
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨hH, u, hu, huH, hes⟩ := (P.app_substitute_iff hY ty t Hx v s).mp hs
      exact ⟨hH, u, hu, huH, by rw [hes]; rfl⟩
    · rintro ⟨hH, u, hu, huH, hdef⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hdef
      exact ⟨s, (P.app_substitute_iff hY ty t Hx v s).mpr ⟨hH, u, hu, huH, hs⟩⟩
  · intro v u hu hdef
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hdef
    obtain ⟨-, u', hu', -, hes⟩ := (P.app_substitute_iff hY ty t Hx v s).mp hs
    have huu : u' = u := by
      funext x
      exact Option.some.inj ((hu' x).symm.trans (hu x))
    subst huu
    rw [hs, hes]

end LTIntRelease.LTInt.Ch2
