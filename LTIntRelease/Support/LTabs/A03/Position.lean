/- Shared formal support for the paper results.
In the paper: Section 1.2.
Related paper statements: Definition 11. -/
import LTIntRelease.Support.LTabs.A02.Correction
import Mathlib

namespace LTIntRelease.LTabs.A03
open scoped BigOperators
open Set Function
open LTIntRelease.LTabs.A01
noncomputable section

/- Paper: Definition 11 "Positional interface" (Section 1.2). -/
/-- Fixed-index row interfaces. Value may depend on both query and key index.
    Local operations and input embedding are kept separate. -/
structure PositionHead (I X Q K V Θ : Type*) where
  allowed : I → Finset I
  query : I → X → Θ → Q
  key : I → X → Θ → K
  score : I → I → Q → K → Θ → ℝ
  value : I → I → X → Θ → V

def rowScore {I X Q K V Θ : Type*} (p : PositionHead I X Q K V Θ)
    (x : I → X) (θ : Θ) (i j : I) : ℝ :=
  p.score i j (p.query i (x i) θ) (p.key j (x j) θ) θ

def rowValue {I X Q K V Θ : Type*} (p : PositionHead I X Q K V Θ)
    (x : I → X) (θ : Θ) (i j : I) : V := p.value i j (x j) θ

def rowWeight {I : Type*} [DecidableEq I] (J : Finset I) (s : I → ℝ) (j : I) : ℝ :=
  if j ∈ J then Real.exp (s j) / (∑ k ∈ J, Real.exp (s k)) else 0

theorem rowWeight_sum {I : Type*} [DecidableEq I] (J : Finset I) (hJ : J.Nonempty)
    (s : I → ℝ) : ∑ j ∈ J, rowWeight J s j = 1 := by
  have hp : 0 < ∑ j ∈ J, Real.exp (s j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) hJ
  calc
    _ = ∑ j ∈ J, Real.exp (s j) / (∑ k ∈ J, Real.exp (s k)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [rowWeight,hj]
    _ = 1 := by rw [← Finset.sum_div, div_self (ne_of_gt hp)]

def rowAggregate {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (J : Finset I) (s : I → ℝ) (v : I → V) : V :=
  ∑ j ∈ J, rowWeight J s j • v j

theorem aggregate_constant {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : Finset I) (w : I → ℝ) (v : I → V) (c : V)
    (hw : ∑ j ∈ J, w j = 1) (hv : ∀ j ∈ J, v j = c) :
    (∑ j ∈ J, w j • v j) = c := by
  calc
    _ = ∑ j ∈ J, w j • c := Finset.sum_congr rfl (fun j hj => by rw [hv j hj])
    _ = (∑ j ∈ J, w j) • c := by rw [Finset.sum_smul]
    _ = c := by rw [hw,one_smul]

theorem softmax_constant {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (J : Finset I) (hJ : J.Nonempty) (s : I → ℝ) (v : I → V) (c : V)
    (hv : ∀ j ∈ J, v j = c) : rowAggregate J s v = c :=
  aggregate_constant J (rowWeight J s) v c (rowWeight_sum J hJ s) hv

/-- Equality of all effective interfaces, not merely of final output. -/
theorem row_congr {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (J : Finset I) (s s' : I → ℝ) (v v' : I → V)
    (hs : ∀ j ∈ J, s j = s' j) (hv : ∀ j ∈ J, v j = v' j) :
    (∀ j ∈ J, rowWeight J s j = rowWeight J s' j) ∧
      rowAggregate J s v = rowAggregate J s' v' := by
  have hd : (∑ k ∈ J, Real.exp (s k)) = ∑ k ∈ J, Real.exp (s' k) :=
    Finset.sum_congr rfl (fun k hk => congrArg Real.exp (hs k hk))
  have hw : ∀ j ∈ J, rowWeight J s j = rowWeight J s' j := by
    intro j hj
    simp [rowWeight,hj,hs j hj,hd]
  refine ⟨hw,?_⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [hw j hj,hv j hj]

/-- Nat-indexed restriction of a common fixed row profile; no future keys. -/
def headEval {X Q K V Θ : Type*} [AddCommGroup V] [Module ℝ V]
    (p : PositionHead ℕ X Q K V Θ) (x : ℕ → X) (θ : Θ) (i : ℕ) : V :=
  rowAggregate (p.allowed i) (rowScore p x θ i) (rowValue p x θ i)

/- Paper: Definition 11 "Positional interface" (Section 1.2). -/
theorem head_prefix {X Q K V Θ : Type*} [AddCommGroup V] [Module ℝ V]
    (p : PositionHead ℕ X Q K V Θ) (hc : ∀ i j, j ∈ p.allowed i → j ≤ i)
    (x y : ℕ → X) (θ : Θ) (i : ℕ) (h : ∀ j ≤ i, x j = y j) :
    headEval p x θ i = headEval p y θ i := by
  apply (row_congr (p.allowed i) _ _ _ _ ?_ ?_).2
  · intro j hj
    simp [rowScore,h i le_rfl,h j (hc i j hj)]
  · intro j hj
    simp [rowValue,h j (hc i j hj)]

theorem head_length_compat {X Q K V Θ : Type*} [AddCommGroup V] [Module ℝ V]
    (p p' : PositionHead ℕ X Q K V Θ) (x y : ℕ → X) (θ : Θ) (i : ℕ)
    (hJ : p.allowed i = p'.allowed i)
    (hs : ∀ j ∈ p.allowed i, rowScore p x θ i j = rowScore p' y θ i j)
    (hv : ∀ j ∈ p.allowed i, rowValue p x θ i j = rowValue p' y θ i j) :
    headEval p x θ i = headEval p' y θ i := by
  unfold headEval
  rw [← hJ]
  exact (row_congr _ _ _ _ _ hs hv).2

/-- The specialization on already computed Q/K vectors. -/
def positionalDot {d : ℕ} (A B : ℕ → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (b : ℕ → ℕ → ℝ) (i j : ℕ) (q k : Fin d → ℝ) : ℝ :=
  (∑ c, A i q c * B j k c) / Real.sqrt (d:ℝ) + b i j

theorem positionalDot_bridge {d : ℕ}
    (A B : ℕ → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (b : ℕ → ℕ → ℝ)
    (i j : ℕ) (q k : Fin d → ℝ) :
    positionalDot A B b i j q k =
      LTIntRelease.LTabs.A02.Modern.dot (A i q) (B j k) / Real.sqrt (d:ℝ) + b i j := rfl

theorem nonseparable_example :
    ¬ ∃ (c : ℝ → ℝ) (p : ℕ → ℝ), ∀ j x, (2:ℝ)^j*x = c x + p j := by
  rintro ⟨c,p,h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  norm_num at h00 h01 h10 h11
  linarith

theorem length_dependent_example :
    ¬ PrefixConsistentOn (E:=fun _ => ℝ) (F:=fun _ => ℝ) (Θ:=Unit) 2
      (fun _ => Set.univ) (fun n z i => z.1 i + (n:ℝ)) := by
  intro h
  have he := (h 1 2 (by decide) (by decide) (by decide)
    ((fun _ => (0:ℝ)),()) (Set.mem_univ _)).2
  have h0 := congrFun he (0:Fin 1)
  norm_num [restrictPrefix] at h0

end
end LTIntRelease.LTabs.A03
