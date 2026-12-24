/- Language and semantic patterns.
In the paper: Section 2.4.
Related paper statements: Definition 123, Lemma 125, Definition 126. -/
import LTIntRelease.Chapter02.Core.Patterns

namespace LTIntRelease.LTInt.P01
universe u v w

variable {V : Type u}

/- Paper: Definition 123 "Term graph" (Section 2.4). -/
def Acyclic (edge : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen edge v v

/- Paper: Lemma 125 "Order and rank of a graph" (Section 2.4). -/
theorem dependency_order (edge : V → V → Prop) (h : Acyclic edge) :
    (∀ v, ¬ Relation.TransGen edge v v) ∧
    (∀ a b c, Relation.TransGen edge a b → Relation.TransGen edge b c →
      Relation.TransGen edge a c) :=
  ⟨h,fun _ _ _ hab hbc => hab.trans hbc⟩

-- The maximum recurrence without assuming a nonempty predecessor set.
/- Paper: Definition 123 "Term graph" (Section 2.4);
   Definition 126 "Order of an occurrence and superimposed family of occurrences" (Section 2.4). -/
def RankSpec (edge : V → V → Prop) (d : V → Nat) : Prop :=
  (∀ a b, edge a b → d a < d b) ∧
  ∀ b, d b = 0 ∨ ∃ a, edge a b ∧ d b = d a + 1

/- Paper: Lemma 125 "Order and rank of a graph" (Section 2.4). -/
theorem rank_strict {edge : V → V → Prop} {d : V → Nat}
    (h : RankSpec edge d) {a b} (p : Relation.TransGen edge a b) :
    d a < d b := by
  induction p with
  | single e => exact h.1 _ _ e
  | tail _ e ih => exact lt_trans ih (h.1 _ _ e)

/- Paper: Definition 123 "Term graph" (Section 2.4). -/
inductive PathLength (edge : V → V → Prop) : V → V → Nat → Prop
  | zero (v) : PathLength edge v v 0
  | tail {a b c n} : PathLength edge a b n → edge b c →
      PathLength edge a c (n+1)

/- Paper: Lemma 125 "Order and rank of a graph" (Section 2.4). -/
theorem path_length_bound {edge : V → V → Prop} {d : V → Nat}
    (h : RankSpec edge d) {a b n} (p : PathLength edge a b n) :
    n ≤ d b := by
  induction p with
  | zero => exact Nat.zero_le _
  | tail _ e ih =>
    have hb := h.1 _ _ e
    omega

/- Paper: Lemma 125 "Order and rank of a graph" (Section 2.4). -/
theorem rank_attained {edge : V → V → Prop} {d : V → Nat} (h : RankSpec edge d) :
    ∀ b, ∃ a, PathLength edge a b (d b) := by
  have aux : ∀ n, ∀ b, d b = n → ∃ a, PathLength edge a b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hb
      rcases h.2 b with hz | ⟨c,hc,he⟩
      · have hn : n = 0 := hb.symm.trans hz
        rw [hn]
        exact ⟨b,.zero b⟩
      · have hlt : d c < n := by omega
        obtain ⟨a,ha⟩ := ih (d c) hlt c rfl
        have hn : d c + 1 = n := by omega
        rw [← hn]
        exact ⟨a,.tail ha hc⟩
  exact fun b => aux (d b) b rfl

/- Paper: Lemma 125 "Order and rank of a graph" (Section 2.4);
   Definition 126 "Order of an occurrence and superimposed family of occurrences" (Section 2.4). -/
theorem rank_longest_path {edge : V → V → Prop} {d : V → Nat}
    (h : RankSpec edge d) (b : V) :
    (∃ a, PathLength edge a b (d b)) ∧
      ∀ a n, PathLength edge a b n → n ≤ d b :=
  ⟨rank_attained h b,fun _ _ p => path_length_bound h p⟩

/- Paper: Lemma 125 "Order and rank of a graph" (Section 2.4). -/
theorem rank_unique {edge : V → V → Prop} {d e : V → Nat}
    (hd : RankSpec edge d) (he : RankSpec edge e) : d = e := by
  funext b
  obtain ⟨a,ha⟩ := rank_attained hd b
  obtain ⟨c,hc⟩ := rank_attained he b
  exact Nat.le_antisymm (path_length_bound he ha) (path_length_bound hd hc)

-- Finite acyclicity -> existence of RankSpec is the first bridge.
-- The role-labelled constructor history and unfolding are the second bridge.
-- No rank is postulated as a consequence of Acyclic in this module.

end LTIntRelease.LTInt.P01
