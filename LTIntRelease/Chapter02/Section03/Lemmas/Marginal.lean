/- Helper lemmas of Section 2.3 of the paper: the full sum with an external factor that is
the indicator of a point of the interface (Corollary 118, item 2). -/
import LTIntRelease.Chapter02.Section03.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v z

section Marginal
variable {Var : Type u} (A : Var → Type v) {K : Type z} [CommSemiring K]

open Classical in
/-- The full sum of a block `ψ` with the external factor `ε_i`, equal to `1` at the point `i` of
the interface `I` and `0` at the other points, is the marginal `ψ̂(i)`. -/
theorem externalFullSum_test {V I : Set Var} (hIV : I ⊆ V) (ψ : P01.Assignment A V → K)
    (i : P01.Assignment A I) :
    externalFullSum A V (κ := PUnit) (fun _ => I) ψ (fun _ w => if w = i then 1 else 0) =
      blockMarginal A V I hIV ψ i := by
  unfold externalFullSum blockMarginal
  have hmem : ∀ x : Var, x ∈ V ∪ ⋃ _ : PUnit, I → x ∈ V := by
    intro x hx
    rcases hx with h | h
    · exact h
    · obtain ⟨_, hk⟩ := Set.mem_iUnion.mp h
      exact hIV hk
  let e : P01.Assignment A (V ∪ ⋃ _ : PUnit, I) → P01.Assignment A V :=
    fun v => P01.restrict A Set.subset_union_left v
  have hbij : Function.Bijective e := by
    constructor
    · intro v1 v2 h
      funext x
      exact congrFun h ⟨x.1, hmem x.1 x.2⟩
    · intro w
      exact ⟨fun x => w ⟨x.1, hmem x.1 x.2⟩, rfl⟩
  calc _ = ∑ᶠ w : P01.Assignment A V, ψ w * (if P01.restrict A hIV w = i then 1 else 0) :=
        finsum_eq_of_bijective e hbij (fun v => by rw [Fintype.prod_unique]; rfl)
    _ = _ := by
        refine finsum_congr (fun w => ?_)
        rw [finsum_eq_if, mul_ite, mul_one, mul_zero]

end Marginal

end LTIntRelease.LTInt.Ch2
