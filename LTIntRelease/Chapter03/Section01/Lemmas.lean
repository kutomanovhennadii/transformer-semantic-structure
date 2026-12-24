/- Helper lemmas of Section 3.1 "The object and admissible transformations" of the paper (Chapter 3).
They connect the definitions of the section with the computation of Chapter 1: completeness of the
boundary, the prefix computation as a composition of steps, the coarse diagram as a diagram of a
chain of steps and its alignment as the change of coordinates of Definition 22, and the output of
a marked alignment of the elementary diagrams. -/
import LTIntRelease.Chapter03.Section01.Definitions
import LTIntRelease.Chapter01.Section01.Lemmas
import LTIntRelease.Chapter01.Section03.Lemmas.Profile

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section

/-- Bridge to Definition 3. Every boundary of a division of the computation is complete: for every
admissible text the state of the prefix computation contains the values of all the live arguments
(`complete_live_boundaries` in `Chapter01/Section01/Lemmas.lean`). -/
theorem Boundary.isComplete {σ : ArchitectureProfile} (B : Boundary σ) : B.IsComplete := by
  intro a ha
  exact (complete_live_boundaries B.D a B.params ha).2.1 B.ell B.ell_le

/-- Bridge for Definition 238. The prefix computation of a text is the composition of the steps
`Division.prefixSteps`, as a map of the state at the boundary `0`, applied to the input state of the
text. -/
theorem Boundary.prefixComputation_eq {σ : ArchitectureProfile} (B : Boundary σ)
    (a : Fin B.n → σ.Token) :
    B.prefixComputation a =
      Division.prefixSteps B.D B.n B.ell (B.D.inputState a B.params) B.params := rfl

/-! ### The coarse diagram as the diagram of a chain of steps -/

/-- The argument of the arrow `v` of a chain of steps that carries the state `y` at the boundary
`v`: the arrow has the single argument, the value `v`. -/
def stepArgument (L : ℕ) (X : ℕ → Type) (v : Fin L) (y : X v.val) :
    ∀ e : (stepGraph L).ins v, X e.1.val :=
  fun e => Eq.rec (motive := fun e' _ => X e'.val) y (Finset.mem_singleton.1 e.2).symm

section StepAlignment
variable {P : Type} {X X' : ℕ → Type}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]
  [∀ l, AddCommGroup (X' l)] [∀ l, Module ℝ (X' l)]

/-- The alignment of two diagrams of a chain of steps by the maps `C_ℓ`, for the parameters `θ` and
`θ'`, is the following condition at every boundary `ℓ < L` and every state `y` at it: the domains
correspond, `(C_ℓ y, θ') ∈ U'_ℓ ↔ (y, θ) ∈ U_ℓ`, and `C_{ℓ+1} F_ℓ(y, θ) = F'_ℓ(C_ℓ y, θ')`
on the domain. -/
theorem stepDiagram_isAlignment_iff_pointwise (L : ℕ) (C : ∀ l, X l ≃ₗ[ℝ] X' l)
    (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (F' : A01.ParamStep X' P) (U' : ∀ l, Set (X' l × P)) (θ θ' : P) :
    (stepDiagram L X id F U).IsAlignment (stepDiagram L X' id F' U') θ θ'
        (fun e => (C e.val).toEquiv) ↔
      ∀ l < L, ∀ y : X l, ((C l y, θ') ∈ U' l ↔ (y, θ) ∈ U l) ∧
        ((y, θ) ∈ U l → C (l + 1) (F l (y, θ)) = F' l (C l y, θ')) := by
  constructor
  · intro h l hl y
    obtain ⟨h1, h2⟩ := h ⟨l, hl⟩ (stepArgument L X ⟨l, hl⟩ y)
    refine ⟨h1, fun hy => ?_⟩
    exact congrFun (h2 hy) ⟨(⟨l, hl⟩ : Fin L).succ, Finset.mem_singleton_self _⟩
  · intro h v x
    obtain ⟨h1, h2⟩ := h v.val v.2 (x ⟨v.castSucc, Finset.mem_singleton_self _⟩)
    refine ⟨h1, fun hx => ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    obtain rfl := Finset.mem_singleton.1 he
    exact h2 hx

/-- Alignment of the diagrams of two chains of steps by linear maps coincides with the consistent
change of coordinates of Definition 22: the alignment of the coarse diagrams for all the shared
parameters `θ` holds if and only if, for every step `ℓ < L`, the second domain is the transported
domain `U'_ℓ = {(C_ℓ x, θ) : (x, θ) ∈ U_ℓ}` (`changedDomain`) and the second step is the
transformed step `F'_ℓ(x'; θ) = C_{ℓ+1} F_ℓ(C_ℓ⁻¹ x'; θ)` (`changedStep`) on it. The coarse diagram
of a division is an instance. -/
theorem stepDiagram_isAlignment_iff (L : ℕ) (C : ∀ l, X l ≃ₗ[ℝ] X' l)
    (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (F' : A01.ParamStep X' P) (U' : ∀ l, Set (X' l × P)) :
    (∀ θ : P, (stepDiagram L X id F U).IsAlignment (stepDiagram L X' id F' U') θ θ
        (fun e => (C e.val).toEquiv)) ↔
      ∀ l < L, U' l = changedDomain C U l ∧ ∀ z ∈ U' l, F' l z = changedStep C F l z := by
  constructor
  · intro h l hl
    have hp := fun θ => (stepDiagram_isAlignment_iff_pointwise L C F U F' U' θ θ).1 (h θ) l hl
    refine ⟨?_, ?_⟩
    · ext ⟨y, θ⟩
      constructor
      · intro hy
        have hy' : (C l ((C l).symm y), θ) ∈ U' l := by simpa using hy
        exact ⟨((C l).symm y, θ), ((hp θ ((C l).symm y)).1).1 hy', by simp⟩
      · rintro ⟨⟨x, θ'⟩, hx, hxy⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        subst h2
        subst h1
        exact ((hp θ' x).1).2 hx
    · rintro ⟨y, θ⟩ hy
      have hmem : ((C l).symm y, θ) ∈ U l := ((hp θ ((C l).symm y)).1).1 (by simpa using hy)
      have h2 := (hp θ ((C l).symm y)).2 hmem
      rw [LinearEquiv.apply_symm_apply] at h2
      exact h2.symm
  · intro h θ
    rw [stepDiagram_isAlignment_iff_pointwise]
    intro l hl y
    obtain ⟨hU, hF⟩ := h l hl
    have hiff : (C l y, θ) ∈ U' l ↔ (y, θ) ∈ U l := by
      rw [hU]
      constructor
      · rintro ⟨⟨x, θ'⟩, hx, hxy⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        subst h2
        have : x = y := (C l).injective h1
        subst this
        exact hx
      · intro hy
        exact ⟨(y, θ), hy, rfl⟩
    refine ⟨hiff, fun hy => ?_⟩
    rw [hF _ (hiff.2 hy)]
    simp [changedStep]

end StepAlignment

/-! ### The output of a marked alignment of the elementary diagrams -/

/-- An alignment of two diagrams of one graph computation, for the parameters `θ` and `θ'`, carries a
run for `θ` to a run for `θ'` (the transport of a run in the proof of Theorem 35, for two different
parameters instead of an action `g`). -/
theorem Diagram.IsAlignment.isRun_map {V Ed Θ : Type} {K : GraphComputation V Ed Θ} {θ θ' : Θ}
    {C : ∀ e, K.space e ≃ K.space e}
    (hC : (Diagram.ofComputation K).IsAlignment (Diagram.ofComputation K) θ θ' C)
    {s : ∀ e, K.space e} (hs : K.IsRun θ s) : K.IsRun θ' (fun e => C e (s e)) := by
  intro v
  obtain ⟨hd, he⟩ := hs v
  obtain ⟨hdom, hop⟩ := hC v (fun e : K.graph.ins v => s e)
  refine ⟨hdom.2 hd, ?_⟩
  funext e
  have h1 := congrFun (hop hd) e
  have h2 := congrFun he e
  exact (congrArg (C e.1) h2).trans h1

/-- A marked alignment of the elementary diagrams of two instances of one profile (Definition 239)
gives equal outputs of the two instances on every admissible text: a text admissible for the first
instance is admissible for the second one, and the outputs of Definition 1 agree. The proof carries
the run of the computation of the first instance to a run of the second one with the alignment
(`Diagram.IsAlignment.isRun_map`) and identifies runs with the values of Definition 1 by
`ArchitectureProfile.graphComputation_isRun_iff` (Chapter 1, the uniqueness of the run behind
Theorem 35). -/
theorem ArchitectureProfile.IsMarkedAlignment.output_eq {σ : ArchitectureProfile} {n : ℕ}
    {z z' : ↥σ.Theta × σ.Ext}
    {C : ∀ e, (ArchitectureProfile.elementaryDiagram σ n).space e ≃
      (ArchitectureProfile.elementaryDiagram σ n).space e}
    (h : ArchitectureProfile.IsMarkedAlignment σ n z z' C)
    {a : Fin n → σ.Token} (ha : σ.Admissible a (σ.paramPair z)) :
    σ.Admissible a (σ.paramPair z') ∧
      σ.output a (σ.paramPair z') = σ.output a (σ.paramPair z) := by
  obtain ⟨hal, hin, hread⟩ := h
  have hrun := (σ.graphComputation_isRun_iff ha.1 ha.2.1 z a (σ.runState a z) rfl).2
    ⟨ha, fun _ => rfl⟩
  have hrun' := Diagram.IsAlignment.isRun_map (K := σ.graphComputation n) hal hrun
  have hinp : C (Sum.inr ()) (σ.runState a z (Sum.inr ())) = a := by
    rw [hin]
    rfl
  obtain ⟨hadm, hval⟩ := (σ.graphComputation_isRun_iff ha.1 ha.2.1 z' a _ hinp).1 hrun'
  refine ⟨hadm, ?_⟩
  have hx : (fun i (u : σ.readout) => σ.value a (σ.paramPair z') u.1 i) =
      fun i (u : σ.readout) => C (Sum.inl u.1) (fun k => σ.value a (σ.paramPair z) u.1 k) i := by
    funext i u
    rw [← hval u.1]
    rfl
  show σ.readoutMap n (fun i (u : σ.readout) => σ.value a (σ.paramPair z') u.1 i)
      (fun k => z'.1.1 k.1) z'.2 =
    σ.readoutMap n (fun i (u : σ.readout) => σ.value a (σ.paramPair z) u.1 i)
      (fun k => z.1.1 k.1) z.2
  rw [hx]
  exact hread (fun i (u : σ.readout) => σ.value a (σ.paramPair z) u.1 i)

end

end LTIntRelease.LTInt.Ch3
