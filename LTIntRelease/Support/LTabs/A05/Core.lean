/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04
import Mathlib

namespace LTIntRelease.LTabs.A05
open scoped BigOperators
open Finset
open LTIntRelease.LTabs.A04
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def rowSoft (u : I → ℝ) : I → ℝ := soft Finset.univ u
def PositiveRow (a : I → ℝ) : Prop :=
  (∀ j, 0 < a j) ∧ (∑ j, a j) = 1
def ShiftEq (u v : I → ℝ) : Prop := ∃ c : ℝ, ∀ j, v j = u j + c

theorem rowSoft_positive (u : I → ℝ) : PositiveRow (rowSoft u) := by
  refine ⟨fun j => soft_pos _ Finset.univ_nonempty u j (mem_univ j), ?_⟩
  exact (soft_prob _ Finset.univ_nonempty u).2

theorem shift_refl (u : I → ℝ) : ShiftEq u u := ⟨0, fun j => by simp⟩
theorem shift_symm {u v : I → ℝ} (h : ShiftEq u v) : ShiftEq v u := by
  obtain ⟨c,hc⟩ := h
  exact ⟨-c, fun j => by rw [hc j]; ring⟩
theorem shift_trans {u v w : I → ℝ} (h : ShiftEq u v) (k : ShiftEq v w) :
    ShiftEq u w := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨c+d,fun j => by rw [hd j,hc j]; ring⟩

theorem shift_iff_pairs (u v : I → ℝ) :
    ShiftEq u v ↔ ∀ j k, v j-v k=u j-u k := by
  constructor
  · rintro ⟨c,hc⟩ j k
    rw [hc j,hc k]; ring
  · intro h
    let k : I := Classical.choice inferInstance
    exact ⟨v k-u k,fun j => by linarith [h j k]⟩

theorem rowSoft_shift (u v : I → ℝ) (h : ShiftEq u v) :
    rowSoft v = rowSoft u := by
  obtain ⟨c,hc⟩ := h
  have e : v = fun j => u j+c := funext hc
  rw [e]
  funext j
  exact soft_shift _ Finset.univ_nonempty u c j

theorem rowSoft_ratio (u : I → ℝ) (j k : I) :
    rowSoft u j / rowSoft u k = Real.exp (u j-u k) := by
  have hp : 0 < A04.mass (Finset.univ : Finset I) (fun j => Real.exp (u j)) :=
    mass_pos _ Finset.univ_nonempty _ (fun _ _ => Real.exp_pos _)
  unfold rowSoft soft A04.weight
  rw [Real.exp_sub]
  field_simp [hp.ne', (Real.exp_pos (u k)).ne']

theorem rowSoft_logRatio (u : I → ℝ) (j k : I) :
    Real.log (rowSoft u j / rowSoft u k) = u j-u k := by
  rw [rowSoft_ratio, Real.log_exp]

theorem rowSoft_eq_iff (u v : I → ℝ) :
    rowSoft v = rowSoft u ↔ ShiftEq u v := by
  constructor
  · intro h
    apply (shift_iff_pairs u v).2
    intro j k
    rw [← rowSoft_logRatio v j k, h, rowSoft_logRatio]
  · exact rowSoft_shift u v

theorem weight_eq_iff_scale (w v : I → ℝ) (hw : ∀ j,0<w j) (hv : ∀ j,0<v j) :
    A04.weight Finset.univ v = A04.weight Finset.univ w ↔
      ∃ c : ℝ, 0<c ∧ ∀ j,v j=c*w j := by
  have hmw := mass_pos (Finset.univ : Finset I) Finset.univ_nonempty w (fun j _ => hw j)
  have hmv := mass_pos (Finset.univ : Finset I) Finset.univ_nonempty v (fun j _ => hv j)
  constructor
  · intro h
    refine ⟨A04.mass Finset.univ v / A04.mass Finset.univ w, div_pos hmv hmw, ?_⟩
    intro j
    have e := congrFun h j
    unfold A04.weight at e
    field_simp [hmw.ne',hmv.ne'] at e ⊢
    nlinarith
  · rintro ⟨c,hc,he⟩
    have e : v = fun j => c*w j := funext he
    rw [e]; funext j
    exact weight_scale _ w c hc hmw.ne' j

theorem positive_row_log (a : I → ℝ) (ha : PositiveRow a) :
    rowSoft (fun j => Real.log (a j)) = a := by
  funext j
  apply positive_rows_realizable Finset.univ a
    ⟨fun j _ => (ha.1 j).le,ha.2⟩ (fun j _ => ha.1 j) j (mem_univ j)

def shiftSetoid : Setoid (I → ℝ) where
  r := ShiftEq
  iseqv := ⟨shift_refl, fun h => shift_symm h, fun h k => shift_trans h k⟩

def shiftToRow : Quotient (shiftSetoid (I:=I)) → {a : I → ℝ // PositiveRow a} :=
  Quotient.lift (fun u => ⟨rowSoft u,rowSoft_positive u⟩)
    (fun u v h => Subtype.ext (rowSoft_shift u v h).symm)

def rowToShift (a : {a : I → ℝ // PositiveRow a}) :
    Quotient (shiftSetoid (I:=I)) :=
  Quotient.mk _ (fun j => Real.log (a.val j))

theorem shift_row_right (a : {a : I → ℝ // PositiveRow a}) :
    shiftToRow (rowToShift a) = a := by
  apply Subtype.ext
  exact positive_row_log a.val a.property

theorem shift_row_left (q : Quotient (shiftSetoid (I:=I))) :
    rowToShift (shiftToRow q) = q := by
  refine Quotient.inductionOn q ?_
  intro u
  apply Quotient.sound
  apply (rowSoft_eq_iff _ _).1
  exact (positive_row_log (rowSoft u) (rowSoft_positive u)).symm

def rowClassEquiv : Quotient (shiftSetoid (I:=I)) ≃ {a : I → ℝ // PositiveRow a} :=
  ⟨shiftToRow,rowToShift,shift_row_left,shift_row_right⟩

theorem rate_eq_zero_iff (a h : I → ℝ) (ha : PositiveRow a) :
    rate Finset.univ a h = 0 ↔ ∃ c : ℝ, ∀ j, h j = c := by
  constructor
  · intro he
    refine ⟨avg Finset.univ a h,?_⟩
    intro j
    have hj := congrFun he j
    change a j*(h j-avg Finset.univ a h)=0 at hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (ha.1 j).ne')
  · rintro ⟨c,hc⟩
    have he : h = fun _ => c := funext hc
    rw [he]
    funext j
    simp [rate, avg_const Finset.univ a ha.2 c]

theorem rate_image_iff (a b : I → ℝ) (ha : PositiveRow a) :
    (∃ h, rate Finset.univ a h = b) ↔ (∑ j,b j)=0 := by
  constructor
  · rintro ⟨h,rfl⟩
    exact rate_mass _ a h ha.2
  · intro hb
    let h : I → ℝ := fun j => b j/a j
    have hm : avg Finset.univ a h=0 := by
      unfold avg
      simp only [smul_eq_mul]
      calc
        _ = ∑ j,b j := by
          apply Finset.sum_congr rfl; intro j hj
          dsimp [h]; field_simp [(ha.1 j).ne']
        _ = 0 := hb
    refine ⟨h,?_⟩
    funext j
    simp only [rate,hm,sub_zero,h]
    field_simp [(ha.1 j).ne']

theorem jacobian_kernel_constant (a h : I → ℝ) (ha : PositiveRow a) :
    jacobian a h = 0 ↔ ∃ c : ℝ,∀ j,h j=c := by
  have e : jacobian a h = rate Finset.univ a h := funext (jacobian_apply a h)
  rw [e]
  exact rate_eq_zero_iff a h ha

theorem jacobian_image_zeroSum (a b : I → ℝ) (ha : PositiveRow a) :
    (∃ h,jacobian a h=b) ↔ ∑ j,b j=0 := by
  simpa only [show ∀ h, jacobian a h=rate Finset.univ a h from
    fun h => funext (jacobian_apply a h)] using rate_image_iff a b ha

theorem singleton_row [Subsingleton I] (u : I → ℝ) (j : I) :
    rowSoft u j=1 := by
  have hs : (Finset.univ : Finset I)={j} := by
    ext k; simp [Subsingleton.elim k j]
  simp [rowSoft,soft,A04.weight,A04.mass,hs,(Real.exp_pos (u j)).ne']

end
end LTIntRelease.LTabs.A05
