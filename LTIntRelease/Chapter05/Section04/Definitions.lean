/- Definitions of Section 5.4 of the paper. The statements are in `Section04.lean`. -/
import LTIntRelease.Chapter05.Core.LadderInformation
import LTIntRelease.Chapter02.Core.Observation

namespace LTIntRelease.LTInt.Ch5
open Finset P04 P01
noncomputable section
universe u v w t x y

/-! ### Definition 475. Merging cost -/

/-- Definition 475. The merging cost `J_j(x, x') = a D(p ‖ m) + b D(p' ‖ m)` of two prefixes with the
masses `a, b` and the laws `p, p'` of the observation, where `m = (a p + b p') / (a + b)`. -/
def mergingCost {B : Type*} [Fintype B] (a b : ℝ) (p p' : B → ℝ) : ℝ :=
  a * finiteKL p (fun o => (a * p o + b * p' o) / (a + b)) +
    b * finiteKL p' (fun o => (a * p o + b * p' o) / (a + b))

/-! ### Definition 478. Distinguishing ports -/

open Classical in
/-- The law of the observation `C_j = obs(Y)` induced by a law `p` of the continuation `Y`. -/
def pushLaw {Y Ob : Type*} [Fintype Y] (obs : Y → Ob) (p : Y → ℝ) (o : Ob) : ℝ :=
  ∑ y, if obs y = o then p y else 0

/-- Definition 478. A finite domain `A` of admissible configurations with positive masses `μ(a)`,
in one external context. The complete state at a complete live boundary is `Z = (z_e)_{e ∈ E}`,
the message of the port `e` being `z e a`. In the configuration `a` the true law of the
continuation is `P a` and the actual law (the prediction of the reader) is `Q a`, a strictly
positive law, since it is a softmax. The observation `C_j` is the map `obs` of the continuation. -/
structure PortDomain where
  /-- the domain of configurations. -/
  A : Type
  [fintypeA : Fintype A]
  /-- the masses `μ(a)`. -/
  μ : A → ℝ
  μ_pos : ∀ a, 0 < μ a
  /-- the set of ports. -/
  E : Type
  /-- the messages of the port `e`. -/
  M : E → Type
  /-- the complete state: the message of the port `e` in the configuration `a`. -/
  z : ∀ e, A → M e
  /-- the continuations. -/
  Y : Type
  [fintypeY : Fintype Y]
  /-- the values of the observation `C_j`. -/
  Ob : Type
  [fintypeOb : Fintype Ob]
  /-- the observation `C_j` as a function of the continuation. -/
  obs : Y → Ob
  /-- the true law `p_X^C(a)`. -/
  P : A → Y → ℝ
  P_nonneg : ∀ a y, 0 ≤ P a y
  P_sum : ∀ a, ∑ y, P a y = 1
  /-- the actual law `q_Z^C(a)`. -/
  Q : A → Y → ℝ
  Q_pos : ∀ a y, 0 < Q a y
  Q_sum : ∀ a, ∑ y, Q a y = 1

attribute [instance] PortDomain.fintypeA PortDomain.fintypeY PortDomain.fintypeOb

namespace PortDomain
variable (D : PortDomain)

/-- Definition 478. `p_j(a)`: the true law of the observation `C_j` in the configuration `a`. -/
def pj (a : D.A) : D.Ob → ℝ := pushLaw D.obs (D.P a)

/-- Definition 478. `q_j(a)`: the actual law of the observation `C_j` in the configuration `a`. -/
def qj (a : D.A) : D.Ob → ℝ := pushLaw D.obs (D.Q a)

/-- Definition 478. `D(a, b) = {e ∈ E : z_e(a) ≠ z_e(b)}`: the set of distinguishing ports. -/
def distinguishing (a b : D.A) : Set D.E := {e | D.z e a ≠ D.z e b}

/-- Definition 478. `δ_j(a, b) = TV(p_j(a), p_j(b))`. -/
def delta (a b : D.A) : ℝ := totalVariation (D.pj a) (D.pj b)

/-- Definition 478. `Δ`: the mean excess risk on the domain, the masses-weighted sum of the
divergences `D(p_X^C(a) ‖ q_Z^C(a))`. -/
def excess : ℝ := ∑ a, D.μ a * finiteKL (D.P a) (D.Q a)

end PortDomain

/-! ### Proposition 481. Contexts and readers -/

/-- Proposition 481. The data of the proposition for a typed partial algebra `S` with observations
`O`. For each type `q`: the indices `x` of the natural inputs, the attained complete state `Z(x)`
and the external object `s(x)`. For every permitted linguistic context `D` (a context of
Definition 134 from the type `q` to the type `t`) there is a standard reader, which on the natural
inputs exactly reproduces the observation of this context, including definedness. -/
structure ContextReaders {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
    (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) where
  /-- the indices of the natural inputs of the type `q`. -/
  X : Q → Type x
  /-- the complete states of the type `q`. -/
  St : Q → Type y
  /-- the attained complete state `Z(x)`. -/
  Z : ∀ q, X q → St q
  /-- the external object `s(x)`. -/
  s : ∀ q, X q → C q
  /-- the permitted linguistic contexts from `q` to `t`. -/
  ctx : ∀ q t, Set (Option (C q) → Option (C t))
  ctx_isContext : ∀ q t D, D ∈ ctx q t → IsContext S q t D
  /-- the standard reader of the context `D`. -/
  reader : ∀ q t D, D ∈ ctx q t → St q → Option (Y t)
  reader_exact : ∀ q t D (hD : D ∈ ctx q t) (a : X q),
    reader q t D hD (Z q a) = (D (some (s q a))).map (O t)

namespace ContextReaders
variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
  {S : Signature.{u, v, w} Q C} {O : ∀ q, C q → Y q} (R : ContextReaders.{u, v, w, t, x, y} S O)

/-- Proposition 481. The equality of the responses of all the indicated readers: the equivalence
relation on the complete states of the type `q` whose quotient is the factor of the complete
states. -/
def readerSetoid (q : Q) : Setoid (R.St q) where
  r z z' := ∀ t D (hD : D ∈ R.ctx q t), R.reader q t D hD z = R.reader q t D hD z'
  iseqv := ⟨fun _ _ _ _ => rfl, fun h t D hD => (h t D hD).symm,
    fun h h' t D hD => (h t D hD).trans (h' t D hD)⟩

end ContextReaders

end
end LTIntRelease.LTInt.Ch5
