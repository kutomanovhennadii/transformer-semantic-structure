/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.Primitive
import LTIntRelease.Support.Literature.ModernProgramSimulation

/- Transport only the existing elementary program algebra.
   No concrete model theorem is used in the abstract existence proof. -/
namespace LTIntRelease.LTabs.A11
open scoped BigOperators
noncomputable section
namespace Transport
open LTIntRelease.Literature.ModernCausal
open AnchorSimulation ReferenceBlocks ProgramSimulation

def toOp {d : ℕ} : Primitive d → Op d
  | .mean F => .mean ⟨F.W,F.bias⟩
  | .hinges F => .ff ⟨F.width,F.W,F.bias,F.out⟩

def fromOp {d : ℕ} : Op d → Primitive d
  | .mean F => .mean ⟨F.W,F.bias⟩
  | .ff F => .hinges ⟨F.width,F.W,F.bias,F.out⟩

theorem to_from {d : ℕ} (op : Op d) : toOp (fromOp op)=op := by
  cases op with
  | mean F => cases F; rfl
  | ff F => cases F; rfl

theorem from_to {d : ℕ} (op : Primitive d) : fromOp (toOp op)=op := by
  cases op with
  | mean F => cases F; rfl
  | hinges F => cases F; rfl

theorem step_eq {d : ℕ} (op : Primitive d) (u : Stream d) :
    step op u = idealStep (toOp op) u := by
  cases op <;> rfl

theorem radius_eq {d : ℕ} (op : Primitive d) (R : ℝ) :
    A11.stepRadius op R = ProgramSimulation.stepRadius (toOp op) R := by
  cases op <;> rfl

theorem lip_eq {d : ℕ} (op : Primitive d) :
    A11.stepLip op = ProgramSimulation.stepLip (toOp op) := by
  cases op <;> rfl

theorem step_bound {d : ℕ} (op : Primitive d) (u : Stream d)
    (R : ℝ) (hR : 0 ≤ R) (h : A11.Cube R u) :
    A11.Cube (A11.stepRadius op R) (step op u) := by
  rw [step_eq,radius_eq]
  intro i j
  exact ideal_step_bound (toOp op) u R hR h i j

theorem step_close {d : ℕ} (op : Primitive d) (u v : Stream d)
    (e : ℝ) (he : 0 ≤ e) (h : A11.Close u v e) :
    A11.Close (step op u) (step op v) (A11.stepLip op * e) := by
  rw [step_eq,step_eq,lip_eq]
  exact ideal_step_close (toOp op) u v e he h

theorem stepRadius_nonneg {d : ℕ} (op : Primitive d) (R : ℝ)
    (hR : 0 ≤ R) : 0 ≤ A11.stepRadius op R := by
  rw [radius_eq]
  exact ProgramSimulation.stepRadius_nonneg _ _ hR

def fromProgram {d : ℕ} (P : ProgramSimulation.Program d) : A11.Program d :=
  ⟨P.depth,fun l => fromOp (P.op l)⟩
def toProgram {d : ℕ} (P : A11.Program d) : ProgramSimulation.Program d :=
  ⟨P.depth,fun l => toOp (P.op l)⟩

theorem from_run {d : ℕ} (P : ProgramSimulation.Program d) (u : Stream d)
    (l : ℕ) : run (fromProgram P) u l = idealStates P u l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [run, ih]
    by_cases h : l < P.depth
    · simp only [run,fromProgram,dif_pos h,idealStates,ih,step_eq,to_from]
    · simp only [run,fromProgram,dif_neg h,idealStates,ih]

theorem to_run {d : ℕ} (P : A11.Program d) (u : Stream d)
    (l : ℕ) : idealStates (toProgram P) u l = run P u l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [idealStates, ih]
    by_cases h : l < P.depth
    · simp only [run,toProgram,dif_pos h,idealStates,ih,step_eq]
    · simp only [run,toProgram,dif_neg h,idealStates,ih]

end Transport
end
end LTIntRelease.LTabs.A11
