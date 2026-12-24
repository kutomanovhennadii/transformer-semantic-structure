/- Chapter 7, Section 7.6: definitions (the natural list, the confirmed pairs and their cost, the refinement of
profiles, the transport of an experiment). -/
import LTIntRelease.Chapter07.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section
universe u

/-- Definition 729: the natural sites `i` of the boundary with their domains `D_i` and labels `λ_i(y)`, specified
independently of the trials; `L` is the set of the external pairs (a type, a class of content). -/
structure Census (Site X L : Type u) where
  domain : Site → Set X
  label : Site → X → L

namespace Census
variable {Site X L : Type u} (S : Census Site X L)

/-- A variable site has at least two classes on the whole of its domain. -/
def IsVariable (i : Site) : Prop :=
  ∃ y ∈ S.domain i, ∃ y' ∈ S.domain i, S.label i y ≠ S.label i y'

/-- `S_var(E)`: the pairs given by the variable sites. -/
def variableList (E : Set X) : Set L := {l | ∃ i, S.IsVariable i ∧ ∃ y ∈ E, y ∈ S.domain i ∧ S.label i y = l}

end Census

/-- Definition 731: a family of declared profiles `p` with verified preconditions. `site p` is the site of the
profile, `Block p` its physical blocks, `F p` the actual continuation, `rows p`, `delta p`, `allowed p` the mandatory
rows, the family `Δ` and the set `C`, `donors p` the domain of the donors `D_{ip}`. By the preconditions the site of a
profile has at least two classes. -/
structure TrialFamily {Site X L : Type u} (S : Census Site X L) where
  Prof : Type u
  site : Prof → Site
  Block : Prof → Type u
  [fin : ∀ p, Fintype (Block p)]
  [dec : ∀ p, DecidableEq (Block p)]
  V : ∀ p, Block p → Type u
  B : Prof → Type u
  T : Prof → Type u
  F : ∀ p, B p → (∀ i, V p i) → Option (T p)
  rows : ∀ p, Set (Row (Block p) (V p) (B p) (T p))
  delta : ∀ p, Set (Finset (Block p))
  allowed : ∀ p, Set (Finset (Block p))
  donors : Prof → Set X
  donors_subset : ∀ p, donors p ⊆ S.domain (site p)
  two_classes : ∀ p, S.IsVariable (site p)

attribute [instance] TrialFamily.fin TrialFamily.dec

namespace TrialFamily
variable {Site X L : Type u} {S : Census Site X L} (P : TrialFamily S)

/-- The group `g` is a witness of the profile `p`. -/
def Passes (p : P.Prof) (g : Finset (P.Block p)) : Prop :=
  Witness (P.F p) (P.rows p) (P.delta p) (P.allowed p) g

/-- `κ_{ip}`: the least size of an admissible proper passing group, or `∞`. -/
def profileCost (p : P.Prof) : ℕ∞ := properCost (P.rows p) (P.F p) (P.delta p) (P.allowed p)

/-- The profile `p` has a donor from `E` with the external pair `l`. -/
def Presents (E : Set X) (l : L) (p : P.Prof) : Prop := ∃ y ∈ E, y ∈ P.donors p ∧ S.label (P.site p) y = l

/-- `d_E(λ)`: the cost of an external pair. -/
def pairCost (E : Set X) (l : L) : ℕ∞ := sInf {n | ∃ p, P.Presents E l p ∧ n = P.profileCost p}

/-- The pairs confirmed on the sample `E` by groups of size at most `k`; `k = ⊤` means no restriction. -/
def confirmed (k : ℕ∞) (E : Set X) : Set L :=
  {l | ∃ p, P.Presents E l p ∧ ∃ g, P.Passes p g ∧ (g.card : ℕ∞) ≤ k}

/-- `N_ζ(k, E)`, and `N_ζ(E)` for `k = ⊤`. -/
def count (k : ℕ∞) (E : Set X) : ℕ := (P.confirmed k E).ncard

end TrialFamily

/-- The replacement of profiles in Lemma 733: every new profile `p'` is a part of the profile `parent p'` with the same
physical labelling, continuation and targets; rows and informational pairs are only removed, `C` is not tightened,
and the donors of the new parts cover all the original donors. -/
structure Refinement {Site X L : Type u} {S : Census Site X L} (P : TrialFamily S) where
  Part : Type u
  parent : Part → P.Prof
  rows : ∀ p', Set (Row (P.Block (parent p')) (P.V (parent p')) (P.B (parent p')) (P.T (parent p')))
  rows_subset : ∀ p', rows p' ⊆ P.rows (parent p')
  delta : ∀ p', Set (Finset (P.Block (parent p')))
  delta_subset : ∀ p', delta p' ⊆ P.delta (parent p')
  allowed : ∀ p', Set (Finset (P.Block (parent p')))
  allowed_superset : ∀ p', P.allowed (parent p') ⊆ allowed p'
  donors : Part → Set X
  donors_subset : ∀ p', donors p' ⊆ S.domain (P.site (parent p'))
  donors_cover : ∀ p, ∀ y ∈ P.donors p, ∃ p', parent p' = p ∧ y ∈ donors p'

/-- The family `𝒫'` of the new profiles. -/
def Refinement.family {Site X L : Type u} {S : Census Site X L} {P : TrialFamily S} (R : Refinement P) :
    TrialFamily S where
  Prof := R.Part
  site p' := P.site (R.parent p')
  Block p' := P.Block (R.parent p')
  V p' := P.V (R.parent p')
  B p' := P.B (R.parent p')
  T p' := P.T (R.parent p')
  F p' := P.F (R.parent p')
  rows := R.rows
  delta := R.delta
  allowed := R.allowed
  donors := R.donors
  donors_subset := R.donors_subset
  two_classes p' := P.two_classes (R.parent p')

section Transport
variable {I I' : Type*} {V : I → Type*} {V' : I' → Type*} {K B T T' : Type*} (e : I ≃ I')
  (β : ∀ i, V i ≃ V' (e i)) (τ : T ≃ T')

/-- The transport of the port vectors by a permutation `e` of the blocks and bijections `β i` of the values. -/
def portMap : (∀ i, V i) ≃ ∀ j, V' j := Equiv.piCongr e β

/-- The transported reader; `τ` transports the targets. -/
def readerMap (F : B → (∀ i, V i) → Option T) : B → (∀ j, V' j) → Option T' :=
  fun b z => (F b ((portMap e β).symm z)).map τ

/-- The transported row. -/
def rowMap (r : Row I V B T) : Row I' V' B T' :=
  ⟨r.context, portMap e β r.donor, portMap e β r.recipient, τ r.target⟩

/-- The transported group. -/
def groupMap (g : Finset I) : Finset I' := g.map e.toEmbedding

/-- The transported profile. -/
def profileMap (p : Profile I V K B T) : Profile I' V' K B T' where
  ctx := p.ctx
  donor k := portMap e β (p.donor k)
  target k := τ (p.target k)
  recipients k := portMap e β '' p.recipients k

end Transport

/-- The data of a transport of the whole experiment: for each profile a permutation of the blocks, bijections of the
values inside the blocks and a bijection of the targets. -/
structure ExperimentTransport {Site X L : Type u} {S : Census Site X L} (P : TrialFamily S) where
  Block : P.Prof → Type u
  [fin : ∀ p, Fintype (Block p)]
  [dec : ∀ p, DecidableEq (Block p)]
  V : ∀ p, Block p → Type u
  T : P.Prof → Type u
  e : ∀ p, P.Block p ≃ Block p
  β : ∀ p i, P.V p i ≃ V p (e p i)
  τ : ∀ p, P.T p ≃ T p

attribute [instance] ExperimentTransport.fin ExperimentTransport.dec

/-- The transported family of profiles. -/
def ExperimentTransport.family {Site X L : Type u} {S : Census Site X L} {P : TrialFamily S}
    (M : ExperimentTransport P) : TrialFamily S where
  Prof := P.Prof
  site := P.site
  Block := M.Block
  V := M.V
  B := P.B
  T := M.T
  F p := readerMap (M.e p) (M.β p) (M.τ p) (P.F p)
  rows p := rowMap (M.e p) (M.β p) (M.τ p) '' P.rows p
  delta p := groupMap (M.e p) '' P.delta p
  allowed p := groupMap (M.e p) '' P.allowed p
  donors := P.donors
  donors_subset := P.donors_subset
  two_classes := P.two_classes

end
end LTIntRelease.LTInt.Ch7
