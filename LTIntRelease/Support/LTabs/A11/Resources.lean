/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.Interpolation
import LTIntRelease.Support.LTabs.A11.ModernBridge

namespace LTIntRelease.LTabs.A11
noncomputable section
open scoped BigOperators
open LTIntRelease.Literature.ModernCausal
open FiniteReference AnchorSimulation ReferenceBlocks DenseDecoder DenseHeads

def workingDim (q o k : ℕ) : ℕ := q+2+2*k*q+o
def slotCount (q o k e : ℕ) : ℕ :=
  let D := workingDim q o k
  (D+1)*((q+1)+o+25+8*D+3*(2+3*k*q+q+e))

theorem workingDim_eq (A O : Type) [Fintype A] [Fintype O] (k : ℕ) :
    dim A O k = workingDim (Fintype.card A) (Fintype.card O) k := by
  simp only [dim,Reg,Tag,workingDim,Fintype.card_sum,Fintype.card_option,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
  ring

theorem slotCount_expand (q o k e : ℕ) :
    slotCount q o k e =
      (workingDim q o k+1)*(q+1)+
      (workingDim q o k+1)*o+
      4*((workingDim q o k+1)*(4+2*workingDim q o k))+
      9*(workingDim q o k+1)+
      3*(workingDim q o k+1)*(1+3*k*q+1+(q+e)) := by
  unfold slotCount
  ring

theorem resource_example : slotCount 2 2 2 4 = 3030 := by
  norm_num [slotCount,workingDim]

-- Derive widths from the actual finite compiler, not an independent
-- arithmetic table. The zero branch still has width one.
def primitiveFFWidth {d : ℕ} : Primitive d → ℕ
  | .mean _ => 1
  | .hinges F => F.width

def concreteFFSpec {d : ℕ} : Primitive d → FFSpec d
  | .mean _ => zeroFF d
  | .hinges F => ⟨F.width,F.W,F.bias,F.out⟩

theorem concreteFF_width {d : ℕ} (op : Primitive d) :
    (concreteFFSpec op).width=primitiveFFWidth op := by
  cases op <;> rfl

theorem compiled_ff {d : ℕ} (op : Primitive d) (ε s t : ℝ) (he : 0<ε) :
    (compileOp (Transport.toOp op) ε s t he).ff =
      actualFF (concreteFFSpec op) ε s t := by
  cases op <;> rfl

theorem compiled_head_count {d : ℕ} (op : Primitive d) (ε s t : ℝ) (he : 0<ε) :
    (compileOp (Transport.toOp op) ε s t he).count=1 := by
  cases op <;> rfl

theorem compiled_qdim {d : ℕ} (op : Primitive d) (ε s t : ℝ) (he : 0<ε)
    (h : Fin (compileOp (Transport.toOp op) ε s t he).count) :
    ((compileOp (Transport.toOp op) ε s t he).heads h).qdim=2 := by
  cases op <;> rfl

theorem compiled_vdim {d : ℕ} (op : Primitive d) (ε s t : ℝ) (he : 0<ε)
    (h : Fin (compileOp (Transport.toOp op) ε s t he).count) :
    ((compileOp (Transport.toOp op) ε s t he).heads h).vdim=d := by
  cases op <;> rfl

section Table
variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A]
  [DecidableEq O] [Nonempty A]

theorem tag_width (k : ℕ) :
    (tagFF (A:=A) (O:=O) k).width=3*k*Fintype.card A := by
  simp [tagFF,ffFrom,Tag]
  ring

theorem decoder_width {k : ℕ} (D : Finset (List A)) (hD : ValidTable D k)
    (f : List A → O) (g : A → O) :
    (decodeFF D hD f g).width=Fintype.card A+D.card := by
  simp [decodeFF,ffFrom]

theorem exception_widths {k : ℕ} (D : Finset (List A)) (hD : ValidTable D k)
    (f : List A → O) (g : A → O) :
    (fun l : Fin 4 => primitiveFFWidth ((Reference.exceptionProgram D hD f g).op l)) =
      ![1,3*k*Fintype.card A,1,Fintype.card A+D.card] := by
  funext l
  fin_cases l
  · rfl
  · exact tag_width (A:=A) (O:=O) k
  · rfl
  · exact decoder_width D hD f g

theorem interpolation_widths {k : ℕ} (F : FFSpec (dim A O k)) :
    (fun l : Fin 4 => primitiveFFWidth ((Interpolation.interpolationProgram F).op l)) =
      ![1,3*k*Fintype.card A,1,F.width] := by
  funext l
  fin_cases l
  · rfl
  · exact tag_width (A:=A) (O:=O) k
  · rfl
  · rfl

-- Every counted slot is associated to a named affine matrix or gain
-- vector in the bias-free witness. Fixed epsilon and RoPE are excluded.
def profileSlots (input output D : ℕ) (widths : Fin 4 → ℕ) : ℕ :=
  (D+1)*input+(D+1)*output+4*((D+1)*(4+2*D))+
    9*(D+1)+∑ l : Fin 4,3*(D+1)*widths l

theorem actual_exception_slot_count {k : ℕ} (D : Finset (List A))
    (hD : ValidTable D k) (f : List A → O) (g : A → O) :
    profileSlots (Fintype.card (Option A)) (Fintype.card O) (dim A O k)
      (fun l : Fin 4 => primitiveFFWidth ((Reference.exceptionProgram D hD f g).op l)) =
      slotCount (Fintype.card A) (Fintype.card O) k D.card := by
  rw [exception_widths D hD f g,workingDim_eq,slotCount_expand]
  simp [profileSlots,Fin.sum_univ_succ]
  ring

end Table
end
end LTIntRelease.LTabs.A11
