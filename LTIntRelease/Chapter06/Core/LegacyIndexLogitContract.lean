/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexAllNextLaws

import LTIntRelease.Chapter06.Core.LegacyIndexFixedReadout

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open scoped BigOperators

noncomputable section

variable {n : ℕ}

def indexReferenceGate (i : ℕ) (truth : Bool) : ℝ :=
  if i=indexFinalReadPos n then addressSign truth else 0

def indexReferenceLogit (n : ℕ) (hn : 0<n) (M : ℝ) (i : ℕ)
    (truth : Bool) (t : IndexFullToken n) : ℝ :=
  scheduledBaseLogit n hn M i t+indexOutputBitWeight t*indexReferenceGate (n:=n) i truth

def indexReferenceShift (n : ℕ) (hn : 0<n) (M : ℝ) (i : ℕ) : ℝ :=
  match indexNextKind n hn i with
  | .deterministic _=>M*(indexOutWidth n:ℝ)
  | .roleA=>Real.log ((indexCategory n 0).card:ℝ)
  | .roleB=>Real.log ((indexCategory n 1).card:ℝ)
  | .uniformBit=>Real.log ((indexCategory n 2).card:ℝ)
  | .finalBit=>finalBitShift

theorem index_scheduled_deterministic_base (hn : 0<n) (M : ℝ) (i : ℕ)
    (a t : IndexFullToken n) (hk : indexNextKind n hn i=.deterministic a) :
    scheduledBaseLogit n hn M i t=
      M*addressDot (fun k=>addressSign (indexOutCode n a k)) (indexOutCode n t) := by
  unfold scheduledBaseLogit indexOutputSchedule indexCategorySchedule addressDot
  simp only [hk,mul_zero,Finset.sum_const_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem index_deterministic_code_margin (M : ℝ) (hM : 0≤M)
    (a t : IndexFullToken n) (ht : t≠a) :
    M*addressDot (fun k=>addressSign (indexOutCode n a k)) (indexOutCode n t)≤
      M*(indexOutWidth n:ℝ)-2*M := by
  have hc : indexOutCode n a≠indexOutCode n t :=
    fun h=>ht ((indexOutCode n).injective h).symm
  have H := exact_address_gap (indexOutCode n a) (indexOutCode n t) hc
  rw [exact_address_dot_self,Fintype.card_fin] at H
  have H' := mul_le_mul_of_nonneg_left H hM
  linarith

theorem index_category_base (hn : 0<n) (M : ℝ) (i : ℕ)
    (j : Fin 3) (t : IndexFullToken n)
    (hc : indexNextKind n hn i =
      (if j=0 then IndexNextKind.roleA else if j=1 then .roleB else .uniformBit)
      ∨ (j=2 ∧ indexNextKind n hn i=.finalBit)) :
    scheduledBaseLogit n hn M i t=categoryLogit (indexCategory n j) M t := by
  rcases hc with hc|⟨hj,hk⟩
  · fin_cases j <;>
      simp [scheduledBaseLogit,indexOutputSchedule,indexCategorySchedule,
        indexOutputCategoryWeight,categoryLogit,Fin.sum_univ_succ] at hc ⊢ <;>
      simp [hc,Fin.sum_univ_succ]
  · subst j
    simp [scheduledBaseLogit,indexOutputSchedule,indexCategorySchedule,
      indexOutputCategoryWeight,categoryLogit,hk,Fin.sum_univ_succ]

theorem index_category_shift_contract (S : Finset (IndexFullToken n))
    (hs : S.Nonempty) (M : ℝ) :
    (∀ t,0<categoryLaw S t→
      categoryLogit S M t=Real.log (S.card:ℝ)+Real.log (categoryLaw S t)) ∧
    (∀ t,categoryLaw S t=0→
      categoryLogit S M t≤Real.log (S.card:ℝ)-M) := by
  have hc : 0<(S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hc1 : 1≤(S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  constructor
  · intro t ht
    have hm : t∈S := by
      by_contra h
      simp [categoryLaw,h] at ht
    simp [categoryLogit,categoryLaw,hm,Real.log_div one_ne_zero hc.ne']
  · intro t ht
    have hm : t∉S := by
      intro h
      simp [categoryLaw,h,hc.ne'] at ht
    have H := Real.log_nonneg hc1
    simp [categoryLogit,hm]
    linarith

theorem index_final_category_membership (t : IndexFullToken n) :
    t∈indexCategory n 2↔∃ b:Bool,t=.lex (.name (.y b)) := by
  simp [indexCategory,Finset.mem_image,eq_comm,or_comm]

theorem index_final_reference_contract (hn : 0<n) (M : ℝ) (truth : Bool) :
    (∀ t,0< indexFinalLaw truth t→
      indexReferenceLogit n hn M (indexFinalReadPos n) truth t=
        finalBitShift+Real.log (indexFinalLaw truth t)) ∧
    (∀ t,indexFinalLaw truth t=0→
      indexReferenceLogit n hn M (indexFinalReadPos n) truth t≤finalBitShift-M) := by
  have hk := (index_next_final_marker n hn _).mpr rfl
  have hbase (t : IndexFullToken n) :=
    index_category_base hn M (indexFinalReadPos n) 2 t (Or.inr ⟨rfl,hk⟩)
  constructor
  · intro t ht
    have hm : ∃ b:Bool,t=.lex (.name (.y b)) := by
      cases t with
      | bos=>simp [indexFinalLaw] at ht
      | eos=>simp [indexFinalLaw] at ht
      | lex t=>
        cases t <;> try simp [indexFinalLaw] at ht
        case name a=>
          cases a <;> try simp [indexFinalLaw] at ht
          case y b=>exact ⟨b,rfl⟩
    obtain ⟨b,rfl⟩ := hm
    rw [indexReferenceLogit,hbase]
    have hm : IndexFullToken.lex (.name (.y b))∈indexCategory n 2 :=
      (index_final_category_membership _).mpr ⟨b,rfl⟩
    simp only [categoryLogit,if_pos hm,indexReferenceGate,if_pos rfl,
      indexOutputBitWeight,indexFinalLaw,zero_add]
    exact final_bit_logit_exact truth b
  · intro t ht
    have hm : t∉indexCategory n 2 := by
      intro h
      obtain ⟨b,rfl⟩ := (index_final_category_membership t).mp h
      exact (index_bit_kernel_positive truth b).ne' ht
    have hw : indexOutputBitWeight t=0 := by
      cases t with
      | bos=>rfl
      | eos=>rfl
      | lex t=>
        cases t <;> try rfl
        case name a=>
          cases a <;> try rfl
          case y b=>exact (hm ((index_final_category_membership _).mpr ⟨b,rfl⟩)).elim
    rw [indexReferenceLogit,hbase,hw]
    simp [categoryLogit,hm]
    linarith [final_bit_shift_nonnegative]

theorem index_reference_logit_contract (hn : 0<n) (M : ℝ) (hM : 0≤M)
    (i : ℕ) (truth : Bool) :
    (∀ t,0< indexScheduledLaw n hn i truth t→
      indexReferenceLogit n hn M i truth t=indexReferenceShift n hn M i+
        Real.log (indexScheduledLaw n hn i truth t)) ∧
    (∀ t,indexScheduledLaw n hn i truth t=0→
      indexReferenceLogit n hn M i truth t≤ indexReferenceShift n hn M i-M) := by
  cases hk : indexNextKind n hn i with
  | deterministic a=>
    have hi : i≠indexFinalReadPos n := by
      intro h
      have H := (index_next_final_marker n hn i).mpr h
      rw [hk] at H
      cases H
    have hlog (t : IndexFullToken n) :
        indexReferenceLogit n hn M i truth t=
          M*addressDot (fun k=>addressSign (indexOutCode n a k)) (indexOutCode n t) := by
      rw [indexReferenceLogit,indexReferenceGate,if_neg hi,
        index_scheduled_deterministic_base hn M i a t hk,mul_zero,add_zero]
    simp only [indexScheduledLaw,indexReferenceShift,hk]
    constructor
    · intro t ht
      have ht' : t=a := by
        by_contra h
        simp [categoryLaw,h] at ht
      subst t
      rw [hlog,exact_address_dot_self,Fintype.card_fin]
      simp [categoryLaw]
    · intro t ht
      have ht' : t≠a := by
        intro h
        subst t
        simp [categoryLaw] at ht
      rw [hlog]
      exact (index_deterministic_code_margin M hM a t ht').trans (by linarith)
  | roleA=>
    have hi : i≠indexFinalReadPos n := by
      intro h
      have H := (index_next_final_marker n hn i).mpr h
      rw [hk] at H
      cases H
    have hbase (t : IndexFullToken n) :=
      index_category_base hn M i 0 t (Or.inl (by simpa using hk))
    simpa [indexScheduledLaw,indexReferenceShift,hk,indexReferenceLogit,
      indexReferenceGate,hi,hbase] using
      index_category_shift_contract (indexCategory n 0) (index_category_nonempty n hn 0) M
  | roleB=>
    have hi : i≠indexFinalReadPos n := by
      intro h
      have H := (index_next_final_marker n hn i).mpr h
      rw [hk] at H
      cases H
    have hbase (t : IndexFullToken n) :=
      index_category_base hn M i 1 t (Or.inl (by simpa using hk))
    simpa [indexScheduledLaw,indexReferenceShift,hk,indexReferenceLogit,
      indexReferenceGate,hi,hbase] using
      index_category_shift_contract (indexCategory n 1) (index_category_nonempty n hn 1) M
  | uniformBit=>
    have hi : i≠indexFinalReadPos n := by
      intro h
      have H := (index_next_final_marker n hn i).mpr h
      rw [hk] at H
      cases H
    have hbase (t : IndexFullToken n) :=
      index_category_base hn M i 2 t (Or.inl (by simpa using hk))
    simpa [indexScheduledLaw,indexReferenceShift,hk,indexReferenceLogit,
      indexReferenceGate,hi,hbase] using
      index_category_shift_contract (indexCategory n 2) (index_category_nonempty n hn 2) M
  | finalBit=>
    have hi := (index_next_final_marker n hn i).mp hk
    subst i
    simpa [indexScheduledLaw,indexReferenceShift,hk,indexFinalLaw] using
      index_final_reference_contract hn M truth

theorem index_output_bit_weight_bound (t : IndexFullToken n) :
    |indexOutputBitWeight t|≤Real.log 3/2 := by
  have hl : 0≤Real.log 3/2 := by positivity
  cases t with
  | bos=>simpa [indexOutputBitWeight] using hl
  | eos=>simpa [indexOutputBitWeight] using hl
  | lex t=>
    cases t <;> try simpa [indexOutputBitWeight] using hl
    case name a=>
      cases a <;> try simpa [indexOutputBitWeight] using hl
      case y b=>simp [indexOutputBitWeight,abs_mul,address_sign_abs,abs_of_nonneg hl]

theorem index_base_logit_bound (hn : 0<n) (M : ℝ) (hM : 0≤M) (i : ℕ)
    (t : IndexFullToken n) :
    |scheduledBaseLogit n hn M i t|≤M*((indexOutWidth n:ℝ)+3) := by
  unfold scheduledBaseLogit
  apply (abs_add_le _ _).trans
  have h1 : |∑ k:Fin (indexOutWidth n),M*addressSign (indexOutCode n t k)*
      indexOutputSchedule n hn i k|≤M*(indexOutWidth n:ℝ) := by
    calc
      _≤∑ k:Fin (indexOutWidth n),|M*addressSign (indexOutCode n t k)*
          indexOutputSchedule n hn i k|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ _k:Fin (indexOutWidth n),M := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul,abs_mul,abs_of_nonneg hM,address_sign_abs,mul_one]
        exact mul_le_of_le_one_right hM (index_output_schedule_bounded n hn i k)
      _=_ := by simp [nsmul_eq_mul]; ring
  have h2 : |∑ j:Fin 3,indexOutputCategoryWeight n M t j*
      indexCategorySchedule n hn i j|≤3*M := by
    calc
      _≤∑ j:Fin 3,|indexOutputCategoryWeight n M t j*
        indexCategorySchedule n hn i j| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _j:Fin 3,M := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have hw : |indexOutputCategoryWeight n M t j|≤M := by
          unfold indexOutputCategoryWeight
          split <;> simp [abs_of_nonneg hM,hM]
        exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
          (mul_le_of_le_one_right hM (index_category_schedule_bounded n hn i j))
      _=_ := by norm_num
  linarith

end

end LTIntRelease.LTInt.P05

