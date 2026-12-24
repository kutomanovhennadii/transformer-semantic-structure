/- Definitions for Proposition 793 (Section 8.12): the price of Definition 650 on the live boundary of the transformer
of Section 5.8 after the first prefix, the finite language, the trials of the required transfer and the ways of
execution in one profile. -/
import LTIntRelease.Chapter05.Section08.Lemmas
import LTIntRelease.Chapter06.Section08.Definitions
import LTIntRelease.Chapter08.Section06.Definitions
import LTIntRelease.Chapter08.Section07.Definitions
import LTIntRelease.Chapter08.Section10.Definitions

namespace LTIntRelease.LTInt.Ch8.Bypass
open Finset Ch5
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section

/-! ### The price for a record of one sign -/

section Sign
variable {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The semantic space of the lower value `χ = uv` on four equiprobable prefixes. -/
def signSpace : Ch6.SemanticSpace (fun _ : Bool × Bool => (1 / 4 : ℝ)) chi 1 where
  h _ s := chi s
  semantic _ _ _ h := h
  centered _ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    norm_num [chi, sg]
  orthonormal i j := by
    rw [if_pos (Subsingleton.elim i j), Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    norm_num [chi, sg]

/-- `E Z`: the mean state. -/
def mean (Z : Bool × Bool → K) : K := ∑ y, (1 / 4 : ℝ) • Z y

/-- `E[χ Z]`: the record is `χ(s) E[χ Z]`. -/
def recMean (Z : Bool × Bool → K) : K := ∑ y, (1 / 4 * chi y) • Z y

/-- The residual of the state. -/
def res (Z : Bool × Bool → K) (s : Bool × Bool) : K := Z s - mean Z - chi s • recMean Z

/-- The three values of the coefficient of the record: the two natural ones and zero. -/
def IsCoef (c : ℝ) : Prop := c = 0 ∨ c = 1 ∨ c = -1

/-- The state of the complete live boundary as one group of consistent arguments (Definition 650). `Z s` is the state
for the first prefix `s`, `G z w` is the response to the question `w`; the record takes its natural values and zero, the
residual takes its natural values, and both vary independently. -/
def signState (Z : Bool × Bool → K) (G : K → Bool → E) :
    Ch6.PortState (Bool × Bool) Bool Unit (fun _ => K) E where
  μ _ := 1 / 4
  μ_pos _ := by norm_num
  μ_sum := by
    rw [sum_const, card_univ, show Fintype.card (Bool × Bool) = 4 from rfl]
    norm_num
  ν _ := 1 / 2
  ν_pos _ := by norm_num
  ν_sum := by
    rw [Fintype.sum_bool]
    norm_num
  Label := ℝ
  S := chi
  r := 1
  H := signSpace
  Z _ := Z
  region := {p | (∃ c, IsCoef c ∧ p.1 = fun _ => c • recMean Z) ∧ ∃ s, p.2 = fun _ => res Z s}
  G j r w := G (mean Z + j () + r ()) w

/-- The full bypass: the zeroing of the record does not change the response. -/
def FullBypass (Z : Bool × Bool → K) (G : K → Bool → E) : Prop := (signState Z G).Yneg = (signState Z G).Y

/-- The reading of the record within the tolerance `1/2`: the record of the donor `s'` with the residual of the
recipient `s` gives the natural response of the donor. -/
def FollowsRecord (Z : Bool × Bool → K) (G : K → Bool → E) : Prop :=
  ∀ s s' w, ‖(signState Z G).G ((signState Z G).records s') ((signState Z G).residuals s) w -
    (signState Z G).Y s' w‖ ≤ 1 / 2

end Sign

/-! ### The boundary of the transformer -/

section Model
variable {A O : Type} [Fintype O] {d L : ℕ} {w : Fin L → ℕ}

/-- The messages of all blocks sent by the `m` positions of the first prefix. -/
abbrev Boundary (d L m : ℕ) := EuclideanSpace ℝ (Fin L × Fin m × Fin (d + 1))

/-- The messages given by a point of the space of the boundary. -/
def toCache {m : ℕ} (z : Boundary d L m) (k j : ℕ) : Fin (d + 1) → ℝ := fun i =>
  if h : k < L ∧ j < m then z (⟨k, h.1⟩, ⟨j, h.2⟩, i) else 0

/-- The natural state of the boundary after the first prefix `x₁(s)`. -/
def boundary (ε : ℝ) (ℒ : TwoPrefixes A) (θ : Theta A O d L w) (s : Bool × Bool) : Boundary d L ℒ.m :=
  (WithLp.equiv 2 _).symm fun z => (transformer ε θ).cacheOf ℒ s z.1 z.2.1 z.2.2

/-- The centered logits: the response up to the common constant, which does not change the prediction. -/
def centered (l : O → ℝ) : EuclideanSpace ℝ O :=
  (WithLp.equiv 2 _).symm fun o => l o - (∑ o', l o') / Fintype.card O

/-- The response of the actual continuation to the question `t(w)` at the state `z` of the boundary. -/
def reader (ε : ℝ) (ℒ : TwoPrefixes A) (θ : Theta A O d L w) (z : Boundary d L ℒ.m) (w' : Bool) :
    EuclideanSpace ℝ O :=
  centered ((transformer ε θ).readout ((transformer ε θ).cont ℒ.m (toCache z) L (ℒ.t w')))

/-- The state of the live boundary of the transformer in the sense of Definition 650. -/
abbrev modelState (ε : ℝ) (ℒ : TwoPrefixes A) (θ : Theta A O d L w) :=
  signState (boundary ε ℒ θ) (reader ε ℒ θ)

/-- The prices of Definition 650 for the transformer `θ`. -/
abbrev ModelPrice (ε : ℝ) (ℒ : TwoPrefixes A) (θ : Theta A O d L w) :=
  {T : Ch6.PortPrice (Bool × Bool) Bool Unit (fun _ => Boundary d L ℒ.m) (EuclideanSpace ℝ O) //
    T.toPortState = modelState ε ℒ θ}

variable [Fintype A]

/-- The ways of execution in the profile of the model `θ` (Definition 771): the configurations of the same profile with
the natural predictions of `θ` on `P`. The cost of a way is its price on the live boundary. A way reads the previously
formed value if it follows the record; it computes the value anew if it is a full bypass. -/
def ways (ε : ℝ) (P : Finset (List A)) (ℒ : TwoPrefixes A) (θ : ParSpace A O d L w) : ExecutionWays.{1} where
  Way := Σ θ' : ParSpace A O d L w, ModelPrice ε ℒ (asTheta θ')
  Functions := ULift.{1} (P → O → ℝ)
  Quality := PUnit
  functions x := ⟨fun p => softmax ((transformer ε (asTheta x.1)).response p.1)⟩
  quality _ := PUnit.unit
  required := ⟨fun p => softmax ((transformer ε (asTheta θ)).response p.1)⟩
  consistent := Set.univ
  reads x := FollowsRecord (boundary ε ℒ (asTheta x.1)) (reader ε ℒ (asTheta x.1))
  computesAnew x := FullBypass (boundary ε ℒ (asTheta x.1)) (reader ε ℒ (asTheta x.1))
  common := 0
  computation _ := 0
  connection x := x.2.1.cost
  transfer _ := 0
  preservation _ := 0

/-- The trials of the required transfer: the record of the donor `s'` is placed at the recipient `s`, and the question
`w` is asked. All 32 trials have equal weights and belong to one history. -/
def trials : TrialCatalog.{0} where
  History := Unit
  Trial _ := (Bool × Bool) × (Bool × Bool) × Bool
  μ _ := 1
  lam _ _ := 1 / 32
  μ_pos _ := one_pos
  μ_sum := by simp
  lam_pos _ _ := by norm_num
  lam_sum _ := by
    rw [sum_const, card_univ, show Fintype.card ((Bool × Bool) × (Bool × Bool) × Bool) = 32 from rfl]
    norm_num

/-- The execution of the trials by the transformer: the actual law of the next symbol against the law `q` of the
language at the donor. -/
def execution [Nonempty O] (ε : ℝ) (ℒ : TwoPrefixes A) (q : List A → O → ℝ) (hq : ∀ p, IsLaw (q p)) :
    CatalogExecution trials (ParSpace A O d L w) where
  Outcome _ := O
  Port _ := ℝ
  result θ i := .law (softmax ((transformer ε (asTheta θ)).readMix ℒ i.2.1 (chi i.2.2.1) (ℒ.t i.2.2.2)))
    (q (ℒ.x₂ (i.2.2.1, i.2.2.2))) (softmax_isLaw _).1 (hq _)
  linkAbsent _ := ∅

end Model

/-! ### The language -/

/-- The logits of the next symbol. After the start symbol the text has the symbols `u`, `v`, then the choice of the use,
then, for the choice `true`, the question `w`, and the last symbol. For the choice `false` the next symbol answers the
lower value `χ = uv`; for the choice `true` the last symbol answers the question about the same value, `χ w`. All other
symbols are equiprobable. -/
def logits : List Bool → Bool → ℝ
  | [u, v, false], a => chi (u, v) * sg a
  | [u, v, true, w], a => chi (u, v) * sg w * sg a
  | _, _ => 0

/-- The text after the start symbol `none`. -/
def symbols (p : List (Option Bool)) : List Bool := p.tail.filterMap id

/-- The conditional law of the next symbol of the language. -/
def law (p : List (Option Bool)) : Bool → ℝ := softmax (logits (symbols p))

/-- The probability of a prefix: the product of the conditional probabilities of its symbols. -/
def mass (p : List (Option Bool)) : ℝ :=
  ∏ i ∈ range (symbols p).length, softmax (logits ((symbols p).take i)) ((symbols p).getD i false)

/-- The prefixes of the texts of five symbols at which the next symbol is predicted. -/
def textPrefixes : Finset (List (Option Bool)) :=
  (range 5).biUnion fun n => univ.image fun f : Fin n → Bool => none :: (List.ofFn f).map some

/-- The first prefixes `(u, v, true)` with the lower value `χ = uv` and the two questions `w`: the repeated
distinguishing uses of one value. -/
def uses : TwoPrefixes (Option Bool) where
  bos := none
  x₁ s := [none, some s.1, some s.2, some true]
  t w := [some w]
  m := 4
  len _ := rfl
  last := ⟨some true, fun _ => rfl⟩
  role j := by
    rcases j with _ | _ | _ | _ | j
    · exact Or.inl fun _ _ _ => rfl
    · exact Or.inl fun _ _ _ => rfl
    · exact Or.inr fun _ _ _ => rfl
    · exact Or.inl fun _ _ _ => rfl
    · exact Or.inl fun _ _ _ => rfl
  t_ne _ := by simp
  inj := by decide
  adm s := ⟨[some s.1.1, some s.1.2, some true, some s.2], rfl, by simp⟩

end
end LTIntRelease.LTInt.Ch8.Bypass
