/- Definitions of Section 2.12 of the paper: "Recognition of an Incomplete Pattern".
Definition 187, and the notation of Theorems 190, 191, Proposition 192 and Lemma 193.
The statements are in `Section12.lean`.

The finite probabilistic language is the structure `FiniteLanguage` of Definition 159
(`Section09/Definitions.lean`); the distinguished occurrence of a pattern of a realization `ω` is
`(p(ω), a(ω)) = L.occ ω`, with the type `L.ptype ω` and the filling `L.fill ω : Fill (L.ptype ω)`.
The one-step laws of Lemma 193 use the existing `P01R.wsum`, `P01R.pmass`, `P01R.cond1`, `P01R.Dstep`
and `P01R.tvW` (`Chapter02/Revised/LateContrast.lean`). -/
import LTIntRelease.Chapter02.Section09.Definitions
import LTIntRelease.Chapter02.Revised.Recognition
import LTIntRelease.Chapter02.Revised.LateContrast

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

/-! ### Definition 187. Posterior distribution -/

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

open Classical in
/-- Definition 187. The residual mass `M_x(p, a) = μ{ω ∈ Ω_x : p(ω) = p, a(ω) = a}`. -/
def resMass (x : List Sym) (p : PT) (a : Fill p) : ℝ :=
  ∑ ω ∈ (L.cyl x).filter (fun ω => L.occ ω = ⟨p, a⟩), L.μ ω

/-- Definition 187. The possible types `Π(x) = {p : M_x(p, a) > 0 for some a}`. -/
def possTypes (x : List Sym) : Set PT := {p | ∃ a : Fill p, 0 < L.resMass x p a}

/-- Definition 187. The type `p` is exactly recognized at the prefix `x`: `Π(x) = {p}`. -/
def ExactlyRecognized (x : List Sym) (p : PT) : Prop := L.possTypes x = {p}

/-- Definition 187. The still admissible fillings `A_p(x) = {a : M_x(p, a) > 0}`. -/
def admFill (x : List Sym) (p : PT) : Set (Fill p) := {a | 0 < L.resMass x p a}

open Classical in
/-- Definition 187. The posterior probability of the type `r_x(p) = (1 / P(x)) ∑_a M_x(p, a)` (the sum over
the fillings `a` of the type `p`; only finitely many terms are nonzero). -/
def postType (x : List Sym) (p : PT) : ℝ := (∑ᶠ a : Fill p, L.resMass x p a) / L.P x

/-- Definition 187. The type `p` is recognized with reliability `1 - ε` at the prefix `x`:
`r_x(p) ≥ 1 - ε`. -/
def RecognizedWithReliability (x : List Sym) (p : PT) (ε : ℝ) : Prop := 1 - ε ≤ L.postType x p

open Classical in
/-- Definition 187. The conditional law given the type, `μ^p_x(E) = μ(E | Ω_x ∩ {p(ω) = p})` of an event
`E ⊆ Ω`; the paper defines it for `r_x(p) > 0`. -/
def typeLaw (x : List Sym) (p : PT) (E : Finset L.Ω) : ℝ :=
  P01R.condLaw L.μ L.str L.ptype x p E

open Classical in
/-- Notation of Theorem 190. The probability `P(E | Ω_x) = μ(E ∩ Ω_x) / P(x)` of an event `E ⊆ Ω` given the
prefix `x`. -/
def postProb (x : List Sym) (E : Finset L.Ω) : ℝ := P01R.condP L.μ L.str x E

open Classical in
/-- Notation of Theorem 190. The event `{Y_fut ∈ B}`, where `Y_fut` is the remainder of the text after `x`
(on the cylinder `Ω_x`) and `B` is a set of continuations. -/
def futEvent (x : List Sym) (B : Set (List Sym)) : Finset L.Ω :=
  univ.filter (fun ω => (L.str ω).drop x.length ∈ B)

open Classical in
/-- Notation of Theorem 190. The total variation distance `TV(P(Y_fut ∈ · | Ω_x), μ^p_x(Y_fut ∈ ·))` of the
laws of the remainder of the text under `P(· | Ω_x)` and under `μ^p_x`: the supremum, over the sets `B` of
continuations, of the differences `|P(Y_fut ∈ B | Ω_x) - μ^p_x(Y_fut ∈ B)|`. -/
def futTV (x : List Sym) (p : PT) : ℝ :=
  sSup {t | ∃ B : Set (List Sym),
    t = |L.postProb x (L.futEvent x B) - L.typeLaw x p (L.futEvent x B)|}

/-! ### Notation of Theorem 191 -/

/-- Notation of Theorem 191. The first `t` symbols of a text, padded with blank symbols (`none`) after
`EOS` to the length `t`. -/
def paddedPrefix (t : ℕ) (y : List Sym) : List (Option Sym) :=
  (y.take t).map some ++ List.replicate (t - y.length) none

open Classical in
/-- Notation of Theorem 191. The cylinder `Ω_{x_t(ω)}` of the realizations with the same first `t` symbols
(padded after `EOS`) as the realization `ω`. -/
def cellAt (t : ℕ) (ω : L.Ω) : Finset L.Ω :=
  univ.filter (fun ω' => paddedPrefix t (L.str ω') = paddedPrefix t (L.str ω))

open Classical in
/-- Notation of Theorem 191. The posterior probability `r_t(ω) = μ(B | Ω_{x_t(ω)})` of an event `B ⊆ Ω` after the
first `t` symbols of the text of `ω`. -/
def postAt (B : Finset L.Ω) (t : ℕ) (ω : L.Ω) : ℝ :=
  (∑ ω' ∈ L.cellAt t ω ∩ B, L.μ ω') / ∑ ω' ∈ L.cellAt t ω, L.μ ω'

end FiniteLanguage

/-! ### Notation of Lemma 193 -/

section LateContrastNotation
variable {α : Type u} [Fintype α]

/-- Notation of Lemma 193. The maximal discrepancy `d_j = max_u D_j(u)` at the step `j` over the histories `u`
of length `j - 1` of positive probability under both laws (`d_j = 0` if there are no such histories). -/
def maxDisc (H : ℕ) (Q Q' : List α → ℝ) (j : ℕ) : ℝ :=
  sSup {t | ∃ u : List α, u.length + 1 = j ∧ 0 < pmass H Q u ∧ 0 < pmass H Q' u ∧
    t = Dstep H Q Q' u}

end LateContrastNotation

end

end LTIntRelease.LTInt.Ch2
