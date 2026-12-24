/- Chapter 7, Section 7.4: definitions (working groups, layers of recipients, costs, the rectangular profile, the
continuation after an intermediate boundary).

A profile `P06.Profile` lists the triples `k ↦ (b, a, t)` (`ctx k`, `donor k`, `target k`) with the sets of their
recipients. Closed masks, atoms, local solutions and vertices are `P06.ClosedMask`, `P06.atoms`, `P06.LocalWorks`,
`P06.Vertex`, `P06.keptBy`, `P06.Compatible`, `P06.saving` in `Chapter07/Core`. -/
import LTIntRelease.Chapter07.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section

section Working
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {K B T : Type*}

/-- Definition 712: the setup of the working groups. The full control `I` passes all rows (in particular, every set
of `Δ` is nonempty), every triple has a recipient, and the preconditions exclude the empty group: `Δ` is nonempty or
two rows with the same `b, v` have different targets. A group is working if `Works F p.rows Δ g`. -/
structure WorkingSetup (p : Profile I V K B T) (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) : Prop where
  full : Works F p.rows Δ univ
  recipients_nonempty : ∀ k, (p.recipients k).Nonempty
  excluded : Δ.Nonempty ∨ ∃ k l v, v ∈ p.recipients k ∧ v ∈ p.recipients l ∧ p.ctx k = p.ctx l ∧
    p.target k ≠ p.target l

/-- Definition 713: the layers `V_{b,a,t}` of the recipients with the control vector `a`. A mask `g` is closed if
`ClosedMask (layers p) g`. -/
def layers (p : Profile I V K B T) : K → Set (∀ i, V i) := p.augmented.recipients

/-- Definition 716: the cost `ℓ_A`, the least size of a local solution in `A`. -/
def localCost (p : Profile I V K B T) (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (A : Finset I) : ℕ :=
  sInf {n | ∃ S, LocalWorks p F Δ A S ∧ S.card = n}

/-- Definition 716: `k_*`, the least size of a working group; the control `I` is allowed. -/
def leastWork (p : Profile I V K B T) (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) : ℕ :=
  sInf {n | ∃ g, Works F p.rows Δ g ∧ g.card = n}

/-- The least size of a proper passing group from `C`; it equals `∞` if there is no such group. -/
def properCost (rows : Set (Row I V B T)) (F : B → (∀ i, V i) → Option T) (Δ C : Set (Finset I)) : ℕ∞ :=
  sInf {n | ∃ g, Witness F rows Δ C g ∧ n = (g.card : ℕ∞)}

/-- The variants of reduction checked by Corollary 719: the pairs of an atom and of its proper subset. -/
def localVariants (p : Profile I V K B T) : Finset (Finset I × Finset I) :=
  (atoms (layers p)).biUnion fun A => (A.powerset.erase A).image fun S => (A, S)

/-- The profile of the rectangular case: in each context `b` every pair of elements of the natural domain `R` is a
donor and a recipient, and the target is the signature `sig b a` of the donor. -/
def productProfile (R : Set (∀ i, V i)) (sig : B → (∀ i, V i) → T) : Profile I V (B × R) B T where
  ctx k := k.1
  donor k := k.2
  target k := sig k.1 k.2
  recipients _ := R

/-- The informational comparisons of the rectangular case: the pairs of the natural domain with different complete
signatures. -/
def productPairs (R : Set (∀ i, V i)) (sig : B → (∀ i, V i) → T) : Set (Finset I) :=
  {d | ∃ x ∈ R, ∃ y ∈ R, (∃ b, sig b x ≠ sig b y) ∧ d = differences x y}

omit [Fintype I] [DecidableEq I] in
/-- The coordinate `i` is essential: its single change on the natural domain changes the signature in at least one
context. -/
def Essential (R : Set (∀ i, V i)) (sig : B → (∀ i, V i) → T) (i : I) : Prop :=
  ∃ b, ∃ x ∈ R, ∃ y ∈ R, (∀ j, j ≠ i → x j = y j) ∧ sig b x ≠ sig b y

end Working

/-- The successive action of the operators after an intermediate boundary; `none` is a failure. -/
def runSteps {W : Type*} : List (W → Option W) → W → Option W
  | [], w => some w
  | f :: l, w => (f w).bind (runSteps l)

end
end LTIntRelease.LTInt.Ch7
