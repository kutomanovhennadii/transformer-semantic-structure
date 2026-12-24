/- Helper lemmas of Section 4.3: relative module and evaluation (Proposition 364). -/
import LTIntRelease.Chapter04.Section03.Definitions
import LTIntRelease.Chapter04.Core.RelativeCompletion

namespace LTIntRelease.LTInt.Ch4
noncomputable section

section Module
variable {H H' : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup H'] [Module ℝ H']
  (E : H →ₗ[ℝ] H') (D W : Submodule ℝ H)

theorem evalTransition_apply (w : H) (hw : w ∈ W) :
    ((evalTransition E D W ⟨D.mkQ w, ⟨w, hw, rfl⟩⟩ : (W.map E).map (D.map E).mkQ) :
      H' ⧸ D.map E) = (D.map E).mkQ (E w) := rfl

/-- Item 1 of Proposition 364. -/
theorem evalTransition_surjective : Function.Surjective (evalTransition E D W) := by
  rintro ⟨z, hz⟩
  obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := hz
  exact ⟨⟨D.mkQ w, ⟨w, hw, rfl⟩⟩, Subtype.ext (evalTransition_apply E D W w hw)⟩

theorem evalTransition_eq_zero_iff (hDW : D ≤ W) (w : H) (hw : w ∈ W) :
    evalTransition E D W ⟨D.mkQ w, ⟨w, hw, rfl⟩⟩ = 0 ↔
      ∃ v ∈ W ⊓ LinearMap.ker E, D.mkQ v = D.mkQ w := by
  have h0 : evalTransition E D W ⟨D.mkQ w, ⟨w, hw, rfl⟩⟩ = 0 ↔ (D.map E).mkQ (E w) = 0 := by
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext ((evalTransition_apply E D W w hw).trans h)
  rw [h0, ← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_map]
  constructor
  · rintro ⟨d, hd, hdw⟩
    refine ⟨w - d, ⟨Submodule.sub_mem _ hw (hDW hd), ?_⟩, ?_⟩
    · show E (w - d) = 0
      rw [map_sub, hdw, sub_self]
    · have hd0 : D.mkQ d = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hd
      rw [map_sub, hd0, sub_zero]
  · rintro ⟨v, ⟨hvW, hvE⟩, hv⟩
    have hwv : w - v ∈ D := by
      rw [← Submodule.ker_mkQ D, LinearMap.mem_ker, map_sub, hv, sub_self]
    refine ⟨w - v, hwv, ?_⟩
    rw [map_sub, (LinearMap.mem_ker.1 hvE), sub_zero]

/-- Item 2 of Proposition 364. -/
theorem evalTransition_ker (hDW : D ≤ W) :
    (LinearMap.ker (evalTransition E D W)).map (W.map D.mkQ).subtype =
      (W ⊓ LinearMap.ker E).map D.mkQ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwx⟩ := x.property
    have hx' : x = ⟨D.mkQ w, ⟨w, hw, rfl⟩⟩ := Subtype.ext hwx.symm
    subst hx'
    obtain ⟨v, hv, hvw⟩ := (evalTransition_eq_zero_iff E D W hDW w hw).1 hx
    exact ⟨v, hv, hvw⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨D.mkQ w, ⟨w, hw.1, rfl⟩⟩, ?_, rfl⟩
    exact (evalTransition_eq_zero_iff E D W hDW w hw.1).2 ⟨w, hw, rfl⟩

theorem evalTransition_injective_iff (hDW : D ≤ W) :
    Function.Injective (evalTransition E D W) ↔ W ⊓ LinearMap.ker E ≤ D := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    have h1 := h ⟨D.mkQ v, ⟨v, hv.1, rfl⟩⟩
      ((evalTransition_eq_zero_iff E D W hDW v hv.1).2 ⟨v, hv, rfl⟩)
    have h0 : D.mkQ v = 0 := congrArg Subtype.val h1
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at h0
    exact h0
  · intro h x hx
    obtain ⟨w, hw, hwx⟩ := x.property
    have hx' : x = ⟨D.mkQ w, ⟨w, hw, rfl⟩⟩ := Subtype.ext hwx.symm
    subst hx'
    obtain ⟨v, hv, hvw⟩ := (evalTransition_eq_zero_iff E D W hDW w hw).1 hx
    apply Subtype.ext
    show D.mkQ w = 0
    rw [← hvw, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact h hv

/-- Item 3 of Proposition 364: isomorphism. -/
theorem evalTransition_bijective_iff (hDW : D ≤ W) :
    Function.Bijective (evalTransition E D W) ↔ W ⊓ LinearMap.ker E ≤ D :=
  ⟨fun h => (evalTransition_injective_iff E D W hDW).1 h.1,
    fun h => ⟨(evalTransition_injective_iff E D W hDW).2 h, evalTransition_surjective E D W⟩⟩

/-- Item 3 of Proposition 364: naturality. -/
theorem evalTransition_natural {D D' W W' : Submodule ℝ H} (hD : D ≤ D') (hW : W ≤ W') :
    (P03.relativeFlag_transition (D.map E) (W.map E) (D'.map E) (W'.map E)
        (Submodule.map_mono hD) (Submodule.map_mono hW)).comp (evalTransition E D W) =
      (evalTransition E D' W').comp (P03.relativeFlag_transition D W D' W' hD hW) := by
  ext x
  obtain ⟨w, hw, he⟩ := x.property
  have hx : x = (⟨D.mkQ w, ⟨w, hw, rfl⟩⟩ : W.map D.mkQ) := Subtype.ext he.symm
  subst hx
  rfl

/-- Item 4 of Proposition 364. -/
theorem evalTransition_bijective_iff_finrank [FiniteDimensional ℝ W] :
    Function.Bijective (evalTransition E D W) ↔
      Module.finrank ℝ (W.map D.mkQ) = Module.finrank ℝ ((W.map E).map (D.map E).mkQ) := by
  constructor
  · intro h
    exact (LinearEquiv.ofBijective _ h).finrank_eq
  · intro h
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2
      (evalTransition_surjective E D W), evalTransition_surjective E D W⟩

end Module

/-- Item 5 of Proposition 364: at most `dim W₀` probes. -/
theorem probes_exist {Dom : Type*} (W₀ : Submodule ℝ (Dom → ℝ)) [FiniteDimensional ℝ W₀] :
    ∃ (m : ℕ) (d : Fin m → Dom), m ≤ Module.finrank ℝ W₀ ∧
      Function.Injective ((LinearMap.pi fun l => LinearMap.proj (d l) :
        (Dom → ℝ) →ₗ[ℝ] (Fin m → ℝ)).domRestrict W₀) := by
  let e : Dom → Module.Dual ℝ W₀ := fun l => (LinearMap.proj l : (Dom → ℝ) →ₗ[ℝ] ℝ).comp W₀.subtype
  obtain ⟨f, hfs, hfspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range e)
  choose d hd using hfs
  refine ⟨_, d, ?_, ?_⟩
  · exact (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq (K := ℝ) (V := W₀)).le
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have hf : ∀ i, f i w = 0 := by
      intro i
      rw [← hd i]
      exact congrFun hw i
    have hle : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (Module.Dual.eval ℝ W₀ w) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hf i
    have hall : ∀ l, e l w = 0 := by
      intro l
      have hmem : e l ∈ Submodule.span ℝ (Set.range f) := by
        rw [hfspan]
        exact Submodule.subset_span ⟨l, rfl⟩
      exact hle hmem
    apply Subtype.ext
    funext l
    exact hall l

end
end LTIntRelease.LTInt.Ch4
