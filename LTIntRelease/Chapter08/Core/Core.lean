/- Language and internal semantic homomorphisms.
In the paper: Sections 8.1, 8.2, 8.3, 8.4, 8.10.
Related paper statements: Proposition 743, Theorem 747, Corollary 748, Theorem 752, Lemma 754,
  Lemma 756, Theorem 757, Theorem 758, Theorem 787. -/
import LTIntRelease.Chapter07.Core.SemanticInterface
import LTIntRelease.Chapter02.Revised.Law
import Mathlib

namespace LTIntRelease.LTInt.P07
open Finset
open scoped BigOperators
noncomputable section

-- The complete joint state, not a product of marginal laws, is transported.
/- Paper: Proposition 743 "Composition of joint semantic operations" (Section 8.1). -/
theorem live_roles_push {X Y R : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [DecidableEq R]
    (G : X → Y) (before : X → R) (after : Y → R)
    (m : X → ℝ) (hkeep : after ∘ G = before) :
    P01R.push after (P01R.push G m) = P01R.push before m := by
  rw [← P01R.push_comp G after m, hkeep]

-- Mathematical projection of independently certified outputs, not a
-- new physical reader. Outer none = refusal, inner none = undefined.
/- Paper: Theorem 752 "Internal homomorphism on sites" (Section 8.3);
   Theorem 757 "Exact correspondence of functional actions" (Section 8.3). -/
theorem covered_record_operation {X A Y S J : Type*}
    (D : Set X) (q : D → A) (F : X → Option (Option Y))
    (out : Y → J) (record : S → J) (classOf : J → Option S)
    (target : X → Option S) (f : A → Option S)
    (hq : Function.Surjective q)
    (hc : ∀ s, classOf (record s) = some s)
    (htarget : ∀ x : D, target x.val = f (q x))
    (htest : P06.RecordTest F out record target D) :
    ∃! g : A → Option S, ∀ x : D,
      (F x.val).map (fun r => r.bind (classOf ∘ out)) = some (g (q x)) := by
  have hf : ∀ x : D,
      (F x.val).map (fun r => r.bind (classOf ∘ out)) = some (f (q x)) := by
    intro x
    rw [← htarget x]
    cases hs : target x.val with
    | none =>
        rw [P06.record_test_undefined F out record target D htest x.property hs]
        rfl
    | some s =>
        obtain ⟨y,hy,hout⟩ :=
          P06.record_test_defined F out record target D htest x.property hs
        rw [hy]
        simp [Function.comp_def,hout,hc]
  refine ⟨f,hf,?_⟩
  intro g hg
  funext a
  obtain ⟨x,rfl⟩ := hq a
  exact Option.some.inj ((hg x).symm.trans (hf x))

-- Complete state includes all live records and next-step admissibility.
def runHistory {X : Type*} (step : ℕ → X → Option X) (x0 : X) : ℕ → Option X
  | 0 => some x0
  | n+1 => (runHistory step x0 n).bind (step n)

/- Paper: Theorem 752 "Internal homomorphism on sites" (Section 8.3);
   Theorem 757 "Exact correspondence of functional actions" (Section 8.3);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4);
   Theorem 787 "Exact discrete functional factor at a nonzero error" (Section 8.10). -/
theorem history_run_sound {X S : Type*}
    (n : ℕ) (step : ℕ → X → Option X) (external : ℕ → S → S)
    (sem : ℕ → S) (x0 : X) (R : ℕ → S → X → Prop)
    (h0 : R 0 (sem 0) x0)
    (hsem : ∀ i < n, sem (i+1) = external i (sem i))
    (hstep : ∀ i < n, ∀ x, R i (sem i) x →
      ∃ y, step i x = some y ∧ R (i+1) (external i (sem i)) y) :
    ∀ i ≤ n, ∃ x, runHistory step x0 i = some x ∧ R i (sem i) x := by
  intro i
  induction i with
  | zero => intro hi; exact ⟨x0,rfl,h0⟩
  | succ i ih =>
      intro hi
      have hlt : i < n := Nat.lt_of_succ_le hi
      obtain ⟨x,hx,hr⟩ := ih (Nat.le_of_lt hlt)
      obtain ⟨y,hy,hry⟩ := hstep i hlt x hr
      refine ⟨y,?_,?_⟩
      · simp [runHistory,hx,hy]
      · rw [hsem i hlt]
        exact hry

-- A fixes the entire recipient and residual state at each c.
/- Paper: Lemma 754 "Controlled response and output representation" (Section 8.3);
   Lemma 756 "Economic condition for the output trial" (Section 8.3). -/
theorem controlled_record_exact {S J C O : Type*}
    (record : S → J) (P : S → C → O) (A : C → J → O)
    (sstar : S) (w : J)
    (hsep : Function.Injective P)
    (hactual : ∀ c s, A c (record s) = P s c)
    (hw : w ∈ Set.range record)
    (hswap : ∀ c, A c w = P sstar c) :
    w = record sstar := by
  obtain ⟨s,rfl⟩ := hw
  have he : P s = P sstar := by
    funext c
    exact (hactual c s).symm.trans (hswap c)
  exact congrArg record (hsep he)

/- Paper: Theorem 747 "Correspondence of observable responses" (Section 8.2);
   Corollary 748 "Distinguishability at nonzero risk" (Section 8.2). -/
theorem diagnostic_row_le {D : Type*} [Fintype D]
    (mu kl : D → ℝ) (hm : ∀ d, 0 ≤ mu d)
    (hk : ∀ d, 0 ≤ kl d) (d : D) :
    mu d * kl d ≤ ∑ e, mu e * kl e := by
  classical
  exact Finset.single_le_sum
    (f := fun e => mu e * kl e)
    (fun e _ => mul_nonneg (hm e) (hk e)) (Finset.mem_univ d)

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem diagnostic_gap {D : Type*} [Fintype D]
    (mu kl : D → ℝ) (muMin c : ℝ)
    (hm : ∀ d, 0 ≤ mu d) (hk : ∀ d, 0 ≤ kl d) (hc : 0 ≤ c)
    (hw : ∃ d, muMin ≤ mu d ∧ c ≤ kl d) :
    muMin * c ≤ ∑ d, mu d * kl d := by
  obtain ⟨d,hd,hd'⟩ := hw
  calc
    muMin * c ≤ mu d * c := mul_le_mul_of_nonneg_right hd hc
    _ ≤ mu d * kl d := mul_le_mul_of_nonneg_left hd' (hm d)
    _ ≤ _ := diagnostic_row_le mu kl hm hk d

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem finite_gap_select {H : Type*}
    (R A : H → ℝ) (hstar a : H) (delta : ℝ)
    (hgap : ∀ h, h ≠ hstar → delta ≤ R h - R hstar)
    (hclose : ∀ h, |A h - R h| < delta/2)
    (hmin : A a ≤ A hstar) : a = hstar := by
  by_contra h
  have h1 := (abs_lt.mp (hclose a)).1
  have h2 := (abs_lt.mp (hclose hstar)).2
  have h3 := hgap a h
  linarith

-- Numeric kernel for marked slots; actual softmax/FFN bridge remains analytic.
/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem uniform_marked_read (v : ℕ → ℝ) (i j : ℕ) (hj : j ≤ i) :
    ((i : ℝ)+1) *
      ((∑ l ∈ range (i+1), if l = j then v l else 0) / ((i : ℝ)+1)) =
      v j := by
  classical
  have hj' : j ∈ range (i+1) := mem_range.mpr (Nat.lt_succ_of_le hj)
  have hs : (∑ l ∈ range (i+1), if l = j then v l else 0) = v j := by
    simp [hj']
  rw [hs]
  have hpos : 0 < (i : ℝ)+1 := by positivity
  field_simp [hpos.ne'] <;> ring

theorem regression_refusal_not_undefined :
    ¬ P06.RecordTest (fun _ : Unit => (none : Option (Option Unit)))
      (id : Unit → Unit) (id : Unit → Unit)
      (fun _ => (none : Option Unit)) Set.univ := by
  intro h
  have he := h () (by simp)
  simp at he

theorem regression_uncontrolled_residual :
    (-1 : ℝ) + 2 = 1 ∧ (-1 : ℝ) ≠ 1 := by norm_num

theorem regression_history_failure :
    runHistory (fun _ (_ : ℕ) => none) 0 2 = none := by
  simp [runHistory]

theorem regression_history_two_steps :
    runHistory (fun _ (x : ℕ) => some (x+1)) 0 2 = some 2 := by
  simp [runHistory]

end
end LTIntRelease.LTInt.P07
