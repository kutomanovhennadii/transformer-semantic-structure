/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Definition 838. -/
import LTIntRelease.Chapter06.Core.LegacyIndexActualPrefixLaw

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01 LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

variable {n : ℕ}

theorem index_deterministic_token_exact (hn : 0<n) (i : ℕ)
    (t : IndexFullToken n) (hk : indexNextKind n hn i=.deterministic t)
    (w : IndexLawWorld n) : indexNextAt i w=t := by
  rcases w with ⟨B,u,v,b⟩
  unfold indexNextAt indexNextKind at *
  by_cases hi : i<15*(n*n)
  · rw [dif_pos hi] at hk
    by_cases hm : i%15=13
    · simp [hm] at hk
    · simp only [if_neg hm,IndexNextKind.deterministic.injEq] at hk
      rw [← hk,index_next_table_row _ _ _ _ _ hi]
      dsimp only
      apply congrArg IndexFullToken.lex
      exact index_row_bit_independent _ _ _ _ _ hm
  · rw [dif_neg hi] at hk
    by_cases h1 : i<15*(n*n)+14
    · rw [if_pos h1] at hk
      have h0 : 15*(n*n)≤ i := by omega
      have hc : i-15*(n*n)<14 := by omega
      rw [index_next_request_row _ _ _ _ _ h0 h1]
      generalize he : i-15*(n*n)=c at hk hc ⊢
      interval_cases c <;> simp_all [indexRowToken]
    · rw [if_neg h1] at hk
      have ht : IndexFullToken.eos=t := IndexNextKind.deterministic.inj hk
      rw [← ht,index_next_end _ _ _ _ _ (by omega)]

theorem index_actual_deterministic_law (hn : 0<n) (i : ℕ)
    (w : IndexLawWorld n) (t y : IndexFullToken n)
    (hk : indexNextKind n hn i=.deterministic t) :
    indexActualLaw i w y=categoryLaw {t} y := by
  unfold indexActualLaw
  exact index_deterministic_conditional (indexWorldMass n) (indexPrefixAt i)
    (indexNextAt i) (indexPrefixAt i w) t (index_actual_prefix_positive hn i w)
    (fun z _=>index_deterministic_token_exact hn i t hk z) y

theorem index_uniform_slot_iff (hn : 0<n) (i : ℕ) :
    indexNextKind n hn i=.uniformBit↔
      ∃ r:Fin (n*n),i=15*r.val+13 := by
  unfold indexNextKind
  by_cases hi : i<15*(n*n)
  · rw [dif_pos hi]
    by_cases hm : i%15=13
    · rw [if_pos hm]
      constructor
      · intro _
        refine ⟨⟨i/15,by omega⟩,?_⟩
        change i=15*(i/15)+13
        omega
      · intro _
        rfl
    · rw [if_neg hm]
      constructor
      · intro h
        cases h
      · rintro ⟨r,hr⟩
        exfalso
        omega
  · rw [dif_neg hi]
    have hn' : ¬∃ r:Fin (n*n),i=15*r.val+13 := by
      rintro ⟨r,hr⟩
      have h := r.isLt
      omega
    rw [iff_false_intro hn']
    split
    · dsimp only
      split <;> try simp
      split <;> try simp
      split <;> simp
    · simp

theorem index_roleA_slot_iff (hn : 0<n) (i : ℕ) :
    indexNextKind n hn i=.roleA↔i=15*(n*n)+6 := by
  unfold indexNextKind
  split
  · split <;> simp <;> omega
  · split
    · dsimp only
      split <;> try (simp; omega)
      split <;> try (simp; omega)
      split <;> simp <;> omega
    · simp
      omega

theorem index_roleB_slot_iff (hn : 0<n) (i : ℕ) :
    indexNextKind n hn i=.roleB↔i=15*(n*n)+4 := by
  unfold indexNextKind
  split
  · split <;> simp <;> omega
  · split
    · dsimp only
      split <;> try (simp; omega)
      split <;> try (simp; omega)
      split <;> simp <;> omega
    · simp
      omega

def indexFinalLaw (truth : Bool) : IndexFullToken n→ℝ
  | .lex (.name (.y b))=>indexBitKernel truth b
  | _=>0

theorem index_actual_final_full_law (hn : 0<n) (w : IndexLawWorld n)
    (t : IndexFullToken n) :
    indexActualLaw (indexFinalReadPos n) w t=
      indexFinalLaw (w.1 w.2.1 w.2.2.1) t := by
  classical
  have hnext (z : IndexLawWorld n) :
      indexNextAt (indexFinalReadPos n) z=indexBitEmission n z.2.2.2 := by
    exact index_schedule_final_token n hn z.1 z.2.1 z.2.2.1 z.2.2.2
  have hp (z : IndexLawWorld n) :
      indexPrefixAt (indexFinalReadPos n) z=indexReachedPrefix z := rfl
  unfold indexActualLaw
  simp_rw [hnext,hp]
  by_cases ht : ∃ b : Bool,indexBitEmission n b=t
  · obtain ⟨b,rfl⟩ := ht
    have hf : (univ : Finset (IndexLawWorld n)).filter
        (fun z=>(indexReachedPrefix z,indexBitEmission n z.2.2.2)=
          (indexReachedPrefix w,indexBitEmission n b))=
        univ.filter (fun z=>(indexReachedPrefix z,z.2.2.2)=(indexReachedPrefix w,b)) := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq,(indexBitEmission n).injective.eq_iff]
    change (∑ z∈univ.filter (fun z=>(indexReachedPrefix z,indexBitEmission n z.2.2.2)=
      (indexReachedPrefix w,indexBitEmission n b)),indexWorldMass n z)/
      prb (indexWorldMass n) indexReachedPrefix (indexReachedPrefix w)=_
    rw [hf]
    exact index_actual_next_token_law hn w b
  · have hf : (univ : Finset (IndexLawWorld n)).filter
        (fun z=>(indexReachedPrefix z,indexBitEmission n z.2.2.2)=(indexReachedPrefix w,t))=∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq,
        Finset.not_mem_empty,iff_false]
      exact fun h=>ht ⟨z.2.2.2,h.2⟩
    have hzero : indexFinalLaw (w.1 w.2.1 w.2.2.1) t=0 := by
      cases t with
      | bos=>rfl
      | eos=>rfl
      | lex t=>
        cases t <;> try rfl
        case name a=>
          cases a <;> try rfl
          case y b=>exact (ht ⟨b,rfl⟩).elim
    change (∑ z∈univ.filter (fun z=>(indexReachedPrefix z,indexBitEmission n z.2.2.2)=
      (indexReachedPrefix w,t)),indexWorldMass n z)/_=_
    rw [hf,Finset.sum_empty,zero_div,hzero]

-- Full actual conditional law on every reached prefix including EOS.

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_actual_scheduled_law (hn : 0<n) (i : ℕ) (w : IndexLawWorld n)
    (t : IndexFullToken n) :
    indexActualLaw i w t=indexScheduledLaw n hn i (w.1 w.2.1 w.2.2.1) t := by
  unfold indexScheduledLaw
  cases h : indexNextKind n hn i with
  | deterministic z=>exact index_actual_deterministic_law hn i w z t h
  | roleA=>
    rw [(index_roleA_slot_iff hn i).mp h]
    exact index_actual_roleA_conditional hn w t
  | roleB=>
    rw [(index_roleB_slot_iff hn i).mp h]
    exact index_actual_roleB_conditional hn w t
  | uniformBit=>
    obtain ⟨r,hr⟩ := (index_uniform_slot_iff hn i).mp h
    rw [hr]
    exact index_actual_table_conditional hn r w t
  | finalBit=>
    rw [(index_next_final_marker n hn i).mp h]
    exact index_actual_final_full_law hn w t

theorem index_actual_law_nonnegative (hn : 0<n) (i : ℕ) (w : IndexLawWorld n)
    (t : IndexFullToken n) : 0≤ indexActualLaw i w t := by
  unfold indexActualLaw
  exact div_nonneg (prb_nonneg _ index_world_nonnegative _ _)
    (index_actual_prefix_positive hn i w).le

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_actual_law_mass (hn : 0<n) (i : ℕ) (w : IndexLawWorld n) :
    ∑ t,indexActualLaw i w t=1 := by
  unfold indexActualLaw
  rw [← Finset.sum_div,index_joint_sum_over_coordinate,
    div_self (index_actual_prefix_positive hn i w).ne']

end

end LTIntRelease.LTInt.P05

