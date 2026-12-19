/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.Spline
import LTIntRelease.Support.LTabs.A11.Projection
import Mathlib.Data.Finset.Sort

namespace LTIntRelease.LTabs.A11
noncomputable section
open scoped BigOperators
open Classical

-- Sort distinct finite scalar nodes without imposing an order on words.
theorem sort_nodes {r : ℕ} (x : Fin r → ℝ) (hx : Function.Injective x) :
    ∃ π : Equiv.Perm (Fin r), StrictMono (x ∘ π) := by
  let S := Finset.univ.image x
  have hS : S.card = r := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hx]
    simp
  let e := S.orderIsoOfFin hS
  let f : Fin r → Fin r := fun i => e.symm ⟨x i,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := e.symm.injective h
    exact hx (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (e j).property
    refine ⟨i,?_⟩
    have ht : (⟨x i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩ : ↥S) =
        e j := Subtype.ext he
    change e.symm ⟨x i,_⟩ = j
    rw [ht,e.symm_apply_apply]
  let E := Equiv.ofBijective f ⟨hf,hs⟩
  refine ⟨E.symm,?_⟩
  have hcomp : x ∘ E.symm = S.orderEmbOfFin hS := by
    funext i
    have hi : f (E.symm i)=i := E.apply_symm_apply i
    have hh := congrArg e hi
    change e (e.symm (⟨x (E.symm i),_⟩ : ↥S))=e i at hh
    rw [e.apply_symm_apply] at hh
    exact congrArg Subtype.val hh
  rw [hcomp]
  exact (S.orderEmbOfFin hS).strictMono

-- Extend a nonempty finite list of strictly increasing knots by a
-- strictly increasing affine tail. No extra interpolation data are used.
def extendKnots {n : ℕ} (x : Fin (n+1) → ℝ) (i : ℕ) : ℝ :=
  if h : i < n+1 then x ⟨i,h⟩
  else x (Fin.last n) + (i:ℝ) - (n:ℝ)

theorem extendKnots_inside {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    extendKnots x i.val = x i := by
  simp [extendKnots,i.isLt]

theorem extendKnots_strict {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) :
    StrictMono (extendKnots x) := by
  intro i j hij
  by_cases hj : j < n+1
  · have hi : i < n+1 := hij.trans hj
    simp only [extendKnots,dif_pos hi,dif_pos hj]
    exact hx (show (⟨i,hi⟩ : Fin (n+1)) < ⟨j,hj⟩ from hij)
  · by_cases hi : i < n+1
    · simp only [extendKnots,dif_pos hi,dif_neg hj]
      have hl : x ⟨i,hi⟩ ≤ x (Fin.last n) :=
        hx.monotone (show (⟨i,hi⟩ : Fin (n+1)) ≤ Fin.last n by
          change i ≤ n; omega)
      have hn : (n:ℝ) < (j:ℝ) := by
        exact_mod_cast (show n < j by omega)
      linarith
    · simp only [extendKnots,dif_neg hi,dif_neg hj]
      have hh : (i:ℝ) < (j:ℝ) := by exact_mod_cast hij
      linarith

def extendValues {n : ℕ} {O : Type*} (v : Fin (n+1) → O → ℝ)
    (i : ℕ) : O → ℝ :=
  if h : i < n+1 then v ⟨i,h⟩ else fun _ => 0

theorem extendValues_inside {n : ℕ} {O : Type*} (v : Fin (n+1) → O → ℝ)
    (i : Fin (n+1)) : extendValues v i.val = v i := by
  simp [extendValues,i.isLt]

theorem finite_spline_nodes {n : ℕ} {O : Type*}
    (x : Fin (n+1) → ℝ) (v : Fin (n+1) → O → ℝ) (hx : StrictMono x)
    (i : Fin (n+1)) (b : O) :
    spline (extendKnots x) (fun j => extendValues v j b) n (x i)=v i b := by
  rw [←extendKnots_inside x i]
  rw [spline_nodes _ _ (extendKnots_strict x hx) n i.val (by omega)]
  rw [extendValues_inside v i]

-- A scalar affine form with an explicit finite hinge implementation.
-- The constant is the zeroth hinge, with affine input identically one.
def hingeWeight {d n : ℕ} (w : Work d) : Fin (n+1) → Work d :=
  Fin.cases (fun _ => 0) (fun _ => w)

def hingeBias {n : ℕ} (x : ℕ → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases 1 (fun j => -x j.val)

def hingeCoeff {n : ℕ} {O : Type*} (x : ℕ → ℝ) (v : ℕ → O → ℝ)
    (b : O) : Fin (n+1) → ℝ :=
  Fin.cases (v 0 b) (fun j =>
    slope x (fun i => v i b) j.val-previousSlope x (fun i => v i b) j.val)

theorem hinge_sum_spline {d n : ℕ} {O : Type*} (w u : Work d)
    (x : ℕ → ℝ) (v : ℕ → O → ℝ) (b : O) :
    (∑ h : Fin (n+1), hingeCoeff x v b h *
      hinge (affineValue (hingeWeight w h) (hingeBias x h) u)) =
      spline x (fun j => v j b) n (affineValue w 0 u) := by
  rw [Fin.sum_univ_succ,spline_sum]
  simp only [hingeCoeff,hingeWeight,hingeBias,Fin.cases_zero,Fin.cases_succ]
  have hzero : affineValue (fun _ : Fin d => 0) 1 u = 1 := by
    simp [affineValue]
  rw [hzero,show hinge 1=1 by norm_num [hinge],mul_one]
  congr 1
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold affineValue
  ring

end
end LTIntRelease.LTabs.A11
