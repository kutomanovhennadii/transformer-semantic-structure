/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 95. -/
import Mathlib

/- Neutral syntax of the four-operation construction.
   No concrete attention, normalization or activation is a premise here. -/
namespace LTIntRelease.LTabs.A11
open scoped BigOperators
noncomputable section

abbrev Work (d : ℕ) := Fin d → ℝ
abbrev Stream (d : ℕ) := ℕ → Work d
def Cube (R : ℝ) {d : ℕ} (u : Stream d) : Prop :=
  ∀ i j, |u i j| ≤ R
def Close {d : ℕ} (u v : Stream d) (e : ℝ) : Prop :=
  ∀ i j, |u i j - v i j| ≤ e

def prefixMap {X Y : Type*} (F : (ℕ → X) → (ℕ → Y)) : Prop :=
  ∀ x y i, (∀ j ≤ i, x j = y j) → F x i = F y i

def mean (i : ℕ) (v : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (i+1), v j) / ((i : ℝ)+1)

def affineValue {d : ℕ} (w : Work d) (b : ℝ) (u : Work d) : ℝ :=
  b + ∑ j, w j * u j

def hinge (x : ℝ) : ℝ := max 0 x

structure MeanSpec (d : ℕ) where
  W : Fin d → Work d
  bias : Work d

structure HingeSpec (d : ℕ) where
  width : ℕ
  W : Fin width → Work d
  bias : Fin width → ℝ
  out : Fin d → Fin width → ℝ

/- Paper: Definition 95 "Component conditions" (Section 1.6). -/
inductive Primitive (d : ℕ)
  | mean (F : MeanSpec d)
  | hinges (F : HingeSpec d)

/- Paper: Definition 95 "Component conditions" (Section 1.6). -/
def step {d : ℕ} (op : Primitive d) (u : Stream d) : Stream d :=
  match op with
  | .mean F => fun i j => u i j +
      mean i (fun t => affineValue (F.W j) (F.bias j) (u t))
  | .hinges F => fun i j => u i j +
      ∑ h, F.out j h * hinge (affineValue (F.W h) (F.bias h) (u i))

theorem mean_prefix (i : ℕ) (u v : ℕ → ℝ)
    (h : ∀ j ≤ i, u j = v j) : mean i u = mean i v := by
  unfold mean
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem step_prefix {d : ℕ} (op : Primitive d) : prefixMap (step op) := by
  intro x y i h
  funext j
  cases op with
  | mean F =>
    simp only [step, h i le_rfl]
    congr 1
    apply mean_prefix
    intro t ht
    rw [h t ht]
  | hinges F =>
    simp only [step, h i le_rfl]

structure Program (d : ℕ) where
  depth : ℕ
  op : Fin depth → Primitive d

def run {d : ℕ} (P : Program d) (u : Stream d) : ℕ → Stream d
  | 0 => u
  | l+1 => if h : l < P.depth then step (P.op ⟨l,h⟩) (run P u l) else run P u l

theorem run_prefix {d : ℕ} (P : Program d) (l : ℕ) :
    prefixMap (fun u => run P u l) := by
  induction l with
  | zero => intro x y i h; exact h i le_rfl
  | succ l ih =>
    intro x y i h
    by_cases hl : l < P.depth
    · simp only [run, dif_pos hl]
      apply step_prefix (P.op ⟨l,hl⟩)
      intro j hj
      exact ih x y j (fun t ht => h t (ht.trans hj))
    · simpa only [run, dif_neg hl] using ih x y i h

def rowSlope {d : ℕ} (w : Work d) : ℝ := ∑ j, |w j|
def affineRadius {d : ℕ} (w : Work d) (b R : ℝ) : ℝ :=
  |b| + rowSlope w * R

def rowRadius {d : ℕ} (op : Primitive d) (R : ℝ) (j : Fin d) : ℝ :=
  match op with
  | .mean F => affineRadius (F.W j) (F.bias j) R
  | .hinges F => ∑ h, |F.out j h| * affineRadius (F.W h) (F.bias h) R

def opSlope {d : ℕ} (op : Primitive d) (j : Fin d) : ℝ :=
  match op with
  | .mean F => rowSlope (F.W j)
  | .hinges F => ∑ h, |F.out j h| * rowSlope (F.W h)

def stepRadius {d : ℕ} (op : Primitive d) (R : ℝ) : ℝ :=
  R + ∑ j, rowRadius op R j
def stepLip {d : ℕ} (op : Primitive d) : ℝ :=
  1 + ∑ j, opSlope op j

theorem rowSlope_nonneg {d : ℕ} (w : Work d) : 0 ≤ rowSlope w := by
  exact Finset.sum_nonneg (fun j _ => abs_nonneg _)

theorem opSlope_nonneg {d : ℕ} (op : Primitive d) (j : Fin d) :
    0 ≤ opSlope op j := by
  cases op with
  | mean F => exact rowSlope_nonneg _
  | hinges F =>
    exact Finset.sum_nonneg
      (fun h _ => mul_nonneg (abs_nonneg _) (rowSlope_nonneg _))

theorem stepLip_nonneg {d : ℕ} (op : Primitive d) : 0 ≤ stepLip op := by
  unfold stepLip
  exact add_nonneg zero_le_one (Finset.sum_nonneg (fun j _ => opSlope_nonneg op j))

theorem close_mono {d : ℕ} {u v : Stream d} {e E : ℝ}
    (h : Close u v e) (he : e ≤ E) : Close u v E :=
  fun i j => (h i j).trans he

theorem close_trans {d : ℕ} {u v w : Stream d} {e E : ℝ}
    (h : Close u v e) (h' : Close v w E) : Close u w (e+E) :=
  fun i j => (abs_sub_le _ (v i j) _).trans (add_le_add (h i j) (h' i j))

theorem cube_of_close {d : ℕ} {u v : Stream d} {R e : ℝ}
    (hv : Cube R v) (h : Close u v e) : Cube (R+e) u := by
  intro i j
  have hh := abs_add_le (v i j) (u i j-v i j)
  rw [show v i j+(u i j-v i j)=u i j by ring] at hh
  exact hh.trans (add_le_add (hv i j) (h i j))

theorem cube_mono {d : ℕ} {u : Stream d} {R S : ℝ}
    (h : Cube R u) (hs : R ≤ S) : Cube S u :=
  fun i j => (h i j).trans hs

end
end LTIntRelease.LTabs.A11
