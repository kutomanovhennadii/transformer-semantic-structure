/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Finite interpolation by one
local layer and its use for tables given by codes. The weights and the biases of the layer do not
depend on the table of values. -/
import LTIntRelease.Support.LTabs.A11.Interpolation

namespace LTIntRelease.LTInt.Ch8
open Finset LTIntRelease.LTabs.A11
noncomputable section

/-- The affine value of the weights `w` on selected coordinates is the weighted sum over the
selected registers. -/
theorem tableLayer_affine {d : ℕ} {J : Type} [Fintype J] (sel : J → Fin d) (a : J → ℝ)
    (u : Work d) :
    affineValue (fun c : Fin d => ∑ j, a j * (if sel j = c then (1 : ℝ) else 0)) 0 u =
      ∑ j, a j * u (sel j) := by
  classical
  unfold affineValue
  rw [zero_add]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_assoc]

/-- One residual ReLU layer adds any prescribed table of values on a finite set of states that are
distinguished by the selected registers `sel`. Its width, weights and biases (those of `F`) depend
only on the states, and it does not touch a register in which all prescribed values are zero. -/
theorem tableLayer_exists {d : ℕ} {I J : Type} [Fintype I] [Fintype J] (sel : J → Fin d)
    (p : I → J → ℝ) (hp : Function.Injective p) :
    ∃ F : HingeSpec d, ∀ y : I → Work d, ∃ out : Fin d → Fin F.width → ℝ,
      (∀ i (u : Work d), (∀ j, u (sel j) = p i j) → ∀ t,
        ∑ n, out t n * hinge (affineValue (F.W n) (F.bias n) u) = y i t) ∧
      ∀ t, (∀ i, y i t = 0) → ∀ n, out t n = 0 := by
  classical
  by_cases hI : IsEmpty I
  · exact ⟨⟨1, fun _ => 0, fun _ => 0, fun _ _ => 0⟩, fun y => ⟨fun _ _ => 0,
      fun i => (hI.false i).elim, fun _ _ _ => rfl⟩⟩
  · rw [not_isEmpty_iff] at hI
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 :=
      ⟨Fintype.card I - 1, by have := Fintype.card_pos (α := I); omega⟩
    let eI : Fin (n + 1) ≃ I := (Fintype.equivFinOfCardEq hn).symm
    let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    let u : Fin (n + 1) → Work (Fintype.card J) := fun i c => p (eI i) (eJ.symm c)
    have hu : Function.Injective u := by
      intro i i' h
      apply eI.injective
      apply hp
      funext j
      have := congrFun h (eJ j)
      simpa [u] using this
    obtain ⟨t, -, ht⟩ := bounded_projection u hu
    let w : Work d := fun c => ∑ j, ((t : ℝ) ^ (eJ j).val) * (if sel j = c then (1 : ℝ) else 0)
    let z : Fin (n + 1) → ℝ := fun i => linearProjection (t : ℝ) (u i)
    obtain ⟨π, hπ⟩ := sort_nodes z ht
    let x : Fin (n + 1) → ℝ := z ∘ π
    have hw : ∀ (k : Fin (n + 1)) (u' : Work d), (∀ j, u' (sel j) = p (eI k) j) →
        affineValue w 0 u' = z k := by
      intro k u' hu'
      have h1 : affineValue w 0 u' = ∑ j, ((t : ℝ) ^ (eJ j).val) * u' (sel j) :=
        tableLayer_affine sel (fun j => (t : ℝ) ^ (eJ j).val) u'
      rw [h1]
      simp_rw [hu']
      change _ = ∑ c : Fin (Fintype.card J), (t : ℝ) ^ c.val * p (eI k) (eJ.symm c)
      rw [← Equiv.sum_comp eJ]
      simp
    let F : HingeSpec d :=
      { width := n + 1 + 1
        W := hingeWeight w
        bias := hingeBias (extendKnots x)
        out := fun _ _ => 0 }
    refine ⟨F, fun y => ?_⟩
    let v : Fin (n + 1) → Fin d → ℝ := fun i => y (eI (π i))
    refine ⟨fun t' h => hingeCoeff (extendKnots x) (extendValues v) t' h, ?_, ?_⟩
    · intro i u' hu' t'
      obtain ⟨k, rfl⟩ := eI.surjective i
      have e1 := hinge_sum_spline (n := n + 1) w u' (extendKnots x) (extendValues v) t'
      change ∑ h, hingeCoeff (extendKnots x) (extendValues v) t' h *
        hinge (affineValue (hingeWeight w h) (hingeBias (extendKnots x) h) u') = _
      rw [e1, hw k u' hu']
      have hx : x (π.symm k) = z k := by simp [x]
      rw [← hx, ← extendKnots_inside x (π.symm k)]
      rw [spline_nodes _ _ (extendKnots_strict x hπ) (n + 1) (π.symm k).val (by omega)]
      rw [extendValues_inside v (π.symm k)]
      simp [v]
    · intro t' ht' h
      show hingeCoeff (extendKnots x) (extendValues v) t' h = 0
      simp only [hingeCoeff]
      have hv : ∀ j, extendValues v j t' = 0 := by
        intro j
        by_cases hj : j < n + 1
        · simp only [extendValues, dif_pos hj, v]
          exact ht' _
        · simp [extendValues, hj]
      refine Fin.cases ?_ (fun j => ?_) h
      · simp [hv]
      · simp [LTIntRelease.LTabs.A11.slope, LTIntRelease.LTabs.A11.previousSlope, hv]

/-- A table whose rows are the codes of the elements of a finite type of descriptors; the added
values depend on the descriptor only through its code. The width, the weights and the biases depend
only on the codes. -/
theorem tableLayer_of_code {d : ℕ} {X J : Type} [Finite X] [Fintype J] (sel : J → Fin d)
    (code : X → J → ℝ) :
    ∃ F : HingeSpec d, ∀ Y : X → Work d, (∀ x x', code x = code x' → Y x = Y x') →
      ∃ out : Fin d → Fin F.width → ℝ,
        (∀ x (u : Work d), (∀ j, u (sel j) = code x j) → ∀ t,
          ∑ n, out t n * hinge (affineValue (F.W n) (F.bias n) u) = Y x t) ∧
        ∀ t, (∀ x, Y x t = 0) → ∀ n, out t n = 0 := by
  classical
  haveI : Finite (Set.range code) := (Set.finite_range code).to_subtype
  letI : Fintype (Set.range code) := Fintype.ofFinite _
  obtain ⟨F, hF⟩ := tableLayer_exists (I := Set.range code) sel
    (fun v => v.1) Subtype.val_injective
  refine ⟨F, fun Y hY => ?_⟩
  obtain ⟨out, h1, h2⟩ := hF (fun v => Y (Classical.choose v.2))
  refine ⟨out, ?_, ?_⟩
  · intro x u hu t
    have := h1 ⟨code x, ⟨x, rfl⟩⟩ u hu t
    rw [this]
    exact congrFun (hY _ _ (Classical.choose_spec (⟨x, rfl⟩ : code x ∈ Set.range code))) t
  · intro t ht
    exact h2 t (fun v => ht _)

section CodeLayer
variable {d : ℕ} {X J : Type} [Finite X] [Fintype J] (sel : J → Fin d) (code : X → J → ℝ)

/-- The common part of the layers for the codes `code`: the width, the weights and the biases. -/
def codeBase : HingeSpec d := Classical.choose (tableLayer_of_code sel code)

/-- The layer that adds the table `Y`. -/
def codeLayer (Y : X → Work d) (hY : ∀ x x', code x = code x' → Y x = Y x') : HingeSpec d where
  width := (codeBase sel code).width
  W := (codeBase sel code).W
  bias := (codeBase sel code).bias
  out := Classical.choose (Classical.choose_spec (tableLayer_of_code sel code) Y hY)

theorem codeLayer_spec (Y : X → Work d) (hY : ∀ x x', code x = code x' → Y x = Y x') :
    (∀ x (u : Work d), (∀ j, u (sel j) = code x j) → ∀ t,
      ∑ n, (codeLayer sel code Y hY).out t n * hinge (affineValue ((codeLayer sel code Y hY).W n)
        ((codeLayer sel code Y hY).bias n) u) = Y x t) ∧
    ∀ t, (∀ x, Y x t = 0) → ∀ n, (codeLayer sel code Y hY).out t n = 0 :=
  Classical.choose_spec (Classical.choose_spec (tableLayer_of_code sel code) Y hY)

end CodeLayer

end
end LTIntRelease.LTInt.Ch8
