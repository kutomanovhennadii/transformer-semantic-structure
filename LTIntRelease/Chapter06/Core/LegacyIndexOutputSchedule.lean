/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPhysicalRead

import Mathlib

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open scoped BigOperators

noncomputable section

def indexObjEquiv (n : ℕ) : IndexObj n ≃ (Fin n ⊕ ((Fin n × Fin n) ⊕ Bool)) where
  toFun
    | .a u => .inl u
    | .p u v => .inr (.inl (u,v))
    | .y b => .inr (.inr b)
  invFun
    | .inl u => .a u
    | .inr (.inl (u,v)) => .p u v
    | .inr (.inr b) => .y b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with u|⟨u,v⟩|b <;> rfl

instance indexObjFintype (n : ℕ) : Fintype (IndexObj n) :=
  Fintype.ofEquiv _ (indexObjEquiv n).symm

abbrev IndexVocabularyCode (n : ℕ) :=
  (IndexObj n × Bool) ⊕ (IndexBase n ⊕ Fin 23)

def indexFullTokenEncode {n : ℕ} : IndexFullToken n → IndexVocabularyCode n
  | .bos => .inr (.inr 0)
  | .eos => .inr (.inr 1)
  | .lex (.name a) => .inl (a,false)
  | .lex (.aliasName a) => .inl (a,true)
  | .lex (.base b) => .inr (.inl b)
  | .lex .ambiguous => .inr (.inr 2)
  | .lex .unknown => .inr (.inr 3)
  | .lex .successors => .inr (.inr 4)
  | .lex .predecessors => .inr (.inr 5)
  | .lex .po => .inr (.inr 6)
  | .lex .ot => .inr (.inr 7)
  | .lex .thenWord => .inr (.inr 8)
  | .lex .pathWord => .inr (.inr 9)
  | .lex .kWord => .inr (.inr 10)
  | .lex .someWord => .inr (.inr 11)
  | .lex .iz => .inr (.inr 12)
  | .lex .linked => .inr (.inr 13)
  | .lex .reverseWord => .inr (.inr 14)
  | .lex .sWord => .inr (.inr 15)
  | .lex .someOblique => .inr (.inr 16)
  | .lex .directly => .inr (.inr 17)
  | .lex .precedes => .inr (.inr 18)
  | .lex .follows => .inr (.inr 19)
  | .lex .za => .inr (.inr 20)
  | .lex .andWord => .inr (.inr 21)
  | .lex .means => .inr (.inr 22)

def indexFullTokenDecode {n : ℕ} : IndexVocabularyCode n → IndexFullToken n
  | .inl (a,b) => if b then .lex (.aliasName a) else .lex (.name a)
  | .inr (.inl b) => .lex (.base b)
  | .inr (.inr i) =>
    match i.val with
    | 0 => .bos
    | 1 => .eos
    | 2 => .lex .ambiguous
    | 3 => .lex .unknown
    | 4 => .lex .successors
    | 5 => .lex .predecessors
    | 6 => .lex .po
    | 7 => .lex .ot
    | 8 => .lex .thenWord
    | 9 => .lex .pathWord
    | 10 => .lex .kWord
    | 11 => .lex .someWord
    | 12 => .lex .iz
    | 13 => .lex .linked
    | 14 => .lex .reverseWord
    | 15 => .lex .sWord
    | 16 => .lex .someOblique
    | 17 => .lex .directly
    | 18 => .lex .precedes
    | 19 => .lex .follows
    | 20 => .lex .za
    | 21 => .lex .andWord
    | 22 => .lex .means
    | _ => .bos

def indexFullTokenEquiv (n : ℕ) : IndexFullToken n ≃ IndexVocabularyCode n where
  toFun := indexFullTokenEncode
  invFun := indexFullTokenDecode
  left_inv t := by cases t with
    | bos => rfl
    | eos => rfl
    | lex t => cases t <;> rfl
  right_inv t := by
    rcases t with ⟨a,b⟩|b|j
    · cases b <;> rfl
    · rfl
    · fin_cases j <;> rfl

instance indexFullTokenFintype (n : ℕ) : Fintype (IndexFullToken n) :=
  Fintype.ofEquiv _ (indexFullTokenEquiv n).symm

instance indexFullTokenDecEq (n : ℕ) : DecidableEq (IndexFullToken n) :=
  Classical.decEq _

instance indexFullTokenNonempty (n : ℕ) : Nonempty (IndexFullToken n) := ⟨.bos⟩

theorem index_full_vocab_card (n : ℕ) :
    Fintype.card (IndexFullToken n)=2*n*n+3*n+28 := by
  rw [Fintype.card_congr (indexFullTokenEquiv n)]
  have h := Fintype.card_congr (indexObjEquiv n)
  simp [IndexVocabularyCode,IndexBase,Fintype.card_sum,Fintype.card_prod] at h ⊢
  rw [h]
  ring

def indexOutWidth (n : ℕ) : ℕ := indexCodeWidth (Fintype.card (IndexFullToken n))

def indexOutCode (n : ℕ) : IndexFullToken n ↪ (Fin (indexOutWidth n) → Bool) :=
  (Fintype.equivFin (IndexFullToken n)).toEmbedding.trans (indexCode _)

inductive IndexNextKind (n : ℕ)
  | deterministic : IndexFullToken n → IndexNextKind n
  | roleA | roleB | uniformBit | finalBit

def indexNextKind (n : ℕ) (hn : 0<n) (i : ℕ) : IndexNextKind n :=
  if h : i<15*(n*n) then
    if i%15=13 then .uniformBit else
      let a := addressEnumeration n ⟨i/15,by omega⟩
      .deterministic (.lex (indexRowToken a.1 a.2 false (i%15)))
  else if i<15*(n*n)+14 then
    let c := i-15*(n*n)
    if c=4 then .roleB else if c=6 then .roleA else if c=13 then .finalBit else
      .deterministic (.lex (indexRowToken ⟨0,hn⟩ ⟨0,hn⟩ false c))
  else .deterministic .eos

theorem index_next_final_marker (n : ℕ) (hn : 0<n) (i : ℕ) :
    indexNextKind n hn i=.finalBit ↔ i=indexFinalReadPos n := by
  unfold indexNextKind indexFinalReadPos
  split
  · split <;> simp <;> omega
  · split
    · dsimp only
      split <;> try (simp; omega)
      split <;> try (simp; omega)
    · simp
      omega

def indexCategory (n : ℕ) (j : Fin 3) : Finset (IndexFullToken n) :=
  if j=0 then univ.image (fun u : Fin n=>.lex (.name (.a u)))
  else if j=1 then univ.image (fun v : Fin n=>.lex (.base (.inr v)))
  else univ.image (fun b : Bool=>.lex (.name (.y b)))

theorem index_category_nonempty (n : ℕ) (hn : 0<n) (j : Fin 3) :
    (indexCategory n j).Nonempty := by
  fin_cases j <;> unfold indexCategory <;> simp only [Fin.zero_eta,Fin.isValue]
  all_goals first
    | exact ⟨_,Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩⟩
    | exact ⟨_,Finset.mem_image.mpr ⟨false,Finset.mem_univ _,rfl⟩⟩

def indexOutputSchedule (n : ℕ) (hn : 0<n) (i : ℕ) (k : Fin (indexOutWidth n)) : ℝ :=
  match indexNextKind n hn i with
  | .deterministic t => addressSign (indexOutCode n t k)
  | _ => 0

def indexCategorySchedule (n : ℕ) (hn : 0<n) (i : ℕ) (j : Fin 3) : ℝ :=
  match indexNextKind n hn i with
  | .roleA => if j=0 then 1 else 0
  | .roleB => if j=1 then 1 else 0
  | .uniformBit | .finalBit => if j=2 then 1 else 0
  | .deterministic _ => 0

theorem index_output_schedule_bounded (n : ℕ) (hn : 0<n) (i : ℕ)
    (k : Fin (indexOutWidth n)) : |indexOutputSchedule n hn i k|≤1 := by
  unfold indexOutputSchedule
  split <;> simp [address_sign_abs]

theorem index_category_schedule_bounded (n : ℕ) (hn : 0<n) (i : ℕ)
    (j : Fin 3) : |indexCategorySchedule n hn i j|≤1 := by
  unfold indexCategorySchedule
  split <;> norm_num <;> split <;> norm_num

def indexScheduledLaw (n : ℕ) (hn : 0<n) (i : ℕ) (truth : Bool) :
    IndexFullToken n → ℝ :=
  match indexNextKind n hn i with
  | .deterministic t => categoryLaw {t}
  | .roleA => categoryLaw (indexCategory n 0)
  | .roleB => categoryLaw (indexCategory n 1)
  | .uniformBit => categoryLaw (indexCategory n 2)
  | .finalBit => fun t=>match t with
    | .lex (.name (.y b)) => indexBitKernel truth b
    | _ => 0

-- The emitted token must be in the scheduled support. This assertion is
-- deliberately weaker than equality to the actual conditional law.

theorem index_schedule_final_token (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) :
    indexFullStream B u v b (indexFinalReadPos n+1)=.lex (.name (.y b)) := by
  unfold indexFullStream indexFinalReadPos
  split <;> try omega
  split <;> try omega
  split <;> try omega
  have h : 1+15*(n*n)+12+1-1-n*n*15=13 := by omega
  rw [h]
  rfl

end

end LTIntRelease.LTInt.P05

