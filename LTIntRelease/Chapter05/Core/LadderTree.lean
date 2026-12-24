/- Training risk and causal use.
In the paper: Sections 5.1, 5.2.
Related paper statements: Definition 447, Lemma 449, Definition 454, Lemma 455, Theorem 456. -/
import LTIntRelease.Chapter05.Core.LadderInformation

/-! Chapter 5 of the paper: finite stopping tree and exact chain rule.
The terminal outcomes are the actual paths, not a conditioned-on-EOS model.
Zero language mass branches are retained; q is strictly positive at each live node. -/
namespace LTIntRelease.LTInt.P04
noncomputable section
open Finset

inductive ContinuationTree (A : Type*) where
  | stop : ContinuationTree A
  | step (p q : A → ℝ) (child : A → ContinuationTree A) : ContinuationTree A

namespace ContinuationTree
universe u
variable {A : Type u} [Fintype A]

def Leaf : ContinuationTree A → Type u
  | .stop => PUnit
  | .step _ _ child => Σ a : A, Leaf (child a)

noncomputable def leafFintype : (t : ContinuationTree A) → Fintype (Leaf t)
  | .stop => inferInstanceAs (Fintype PUnit)
  | .step _ _ child => by
    change Fintype (Σ a : A, Leaf (child a))
    letI (a : A) : Fintype (Leaf (child a)) := leafFintype (child a)
    infer_instance
attribute [instance] leafFintype

def leafP : (t : ContinuationTree A) → Leaf t → ℝ
  | .stop, _ => 1
  | .step p _ child, w => p w.1 * leafP (child w.1) w.2

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2). -/
def leafQ : (t : ContinuationTree A) → Leaf t → ℝ
  | .stop, _ => 1
  | .step _ q child, w => q w.1 * leafQ (child w.1) w.2

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2). -/
def leafWord : (t : ContinuationTree A) → Leaf t → List A
  | .stop, _ => []
  | .step _ _ child, w => w.1 :: leafWord (child w.1) w.2

def Valid : ContinuationTree A → Prop
  | .stop => True
  | .step p q child =>
    (∀ a, 0 ≤ p a) ∧ (∀ a, 0 < q a) ∧ (∑ a, p a = 1) ∧
      (∑ a, q a = 1) ∧ ∀ a, Valid (child a)

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2). -/
theorem leafWord_injective (t : ContinuationTree A) : Function.Injective (leafWord t) := by
  induction t with
  | stop =>
    intro u v _
    cases u; cases v; rfl
  | step p q child ih =>
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    change a :: leafWord (child a) u = b :: leafWord (child b) v at h
    obtain ⟨hab,hrest⟩ := List.cons.inj h
    subst b
    have huv := ih a hrest
    subst v
    rfl

theorem leafP_nonneg (t : ContinuationTree A) (h : Valid t) :
    ∀ w, 0 ≤ leafP t w := by
  induction t with
  | stop => intro w; simp [leafP]
  | step p q child ih =>
    intro w
    exact mul_nonneg (h.1 w.1) (ih w.1 (h.2.2.2.2 w.1) w.2)

theorem leafQ_pos (t : ContinuationTree A) (h : Valid t) :
    ∀ w, 0 < leafQ t w := by
  induction t with
  | stop => intro w; simp [leafQ]
  | step p q child ih =>
    intro w
    exact mul_pos (h.2.1 w.1) (ih w.1 (h.2.2.2.2 w.1) w.2)

theorem leafP_sum (t : ContinuationTree A) (h : Valid t) :
    ∑ w : Leaf t, leafP t w = 1 := by
  induction t with
  | stop => simp [Leaf, leafP, leafFintype]
  | step p q child ih =>
    change (∑ w : Σ a : A, Leaf (child a), p w.1 * leafP (child w.1) w.2) = 1
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, fun a => ih a (h.2.2.2.2 a), mul_one]
    exact h.2.2.1

/- Paper: Lemma 455 "Refinement of the model distribution" (Section 5.2). -/
theorem leafQ_sum (t : ContinuationTree A) (h : Valid t) :
    ∑ w : Leaf t, leafQ t w = 1 := by
  induction t with
  | stop => simp [Leaf, leafQ, leafFintype]
  | step p q child ih =>
    change (∑ w : Σ a : A, Leaf (child a), q w.1 * leafQ (child w.1) w.2) = 1
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, fun a => ih a (h.2.2.2.2 a), mul_one]
    exact h.2.2.2.1

def logTerm (p q : ℝ) : ℝ := p*(Real.log p-Real.log q)

theorem logTerm_mul (p r q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    logTerm (p*r) (q*s) = r*logTerm p q + p*logTerm r s := by
  by_cases hp : p = 0
  · simp [hp, logTerm]
  by_cases hr : r = 0
  · simp [hr, logTerm]
  unfold logTerm
  rw [Real.log_mul hp hr, Real.log_mul hq.ne' hs.ne']
  ring

/-- Normalized accumulated excess risk above a node: local KL plus its child risks,
weighted by the true next-symbol probabilities. -/
def conditionalExcess : ContinuationTree A → ℝ
  | .stop => 0
  | .step p q child => finiteKL p q + ∑ a, p a * conditionalExcess (child a)

/-- Unnormalized risk above a node with its actual language mass m.
This is defined independently of the terminal KL. -/
def weightedExcess (m : ℝ) : ContinuationTree A → ℝ
  | .stop => 0
  | .step p q child =>
    m * finiteKL p q + ∑ a, weightedExcess (m*p a) (child a)

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Theorem 456 "Recognition hierarchy" (Section 5.2). -/
theorem weightedExcess_eq (t : ContinuationTree A) (m : ℝ) :
    weightedExcess m t = m * conditionalExcess t := by
  induction t generalizing m with
  | stop => simp [weightedExcess, conditionalExcess]
  | step p q child ih =>
    simp only [weightedExcess, conditionalExcess, ih, mul_add, Finset.mul_sum, mul_assoc]

/- Paper: Theorem 456 "Recognition hierarchy" (Section 5.2). -/
/-- Exact chain rule, including branches with zero true probability. -/
theorem terminal_KL_chain (t : ContinuationTree A) (h : Valid t) :
    finiteKL (leafP t) (leafQ t) = conditionalExcess t := by
  induction t with
  | stop => simp [finiteKL, leafP, leafQ, leafFintype, Leaf, conditionalExcess,
      InformationTheory.klFun]
  | step p q child ih =>
    have hv : ∀ a, Valid (child a) := h.2.2.2.2
    have hlP : ∀ a, ∑ w : Leaf (child a), leafP (child a) w = 1 :=
      fun a => leafP_sum (child a) (hv a)
    have hlQ : ∀ a, ∑ w : Leaf (child a), leafQ (child a) w = 1 :=
      fun a => leafQ_sum (child a) (hv a)
    rw [finiteKL_eq_log _ _ (leafQ_pos _ h)
      ((leafP_sum _ h).trans (leafQ_sum _ h).symm)]
    change (∑ w : Σ a : A, Leaf (child a),
      logTerm (p w.1 * leafP (child w.1) w.2) (q w.1 * leafQ (child w.1) w.2)) =
      finiteKL p q + ∑ a, p a * conditionalExcess (child a)
    rw [Fintype.sum_sigma]
    have hs : ∀ a, (∑ w : Leaf (child a),
        logTerm (p a * leafP (child a) w) (q a * leafQ (child a) w)) =
          logTerm (p a) (q a) + p a * conditionalExcess (child a) := by
      intro a
      calc
        _ = ∑ w : Leaf (child a), (leafP (child a) w * logTerm (p a) (q a) +
            p a * logTerm (leafP (child a) w) (leafQ (child a) w)) := by
          apply Finset.sum_congr rfl
          intro w _
          exact logTerm_mul _ _ _ _ (h.2.1 a) (leafQ_pos (child a) (hv a) w)
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hlP a, one_mul, ← Finset.mul_sum]
          congr 1
          rw [← ih a (hv a), finiteKL_eq_log _ _ (leafQ_pos _ (hv a))
            ((hlP a).trans (hlQ a).symm)]
          rfl
    simp_rw [hs]
    rw [Finset.sum_add_distrib, finiteKL_eq_log p q h.2.1 (h.2.2.1.trans h.2.2.2.1.symm)]
    rfl

/-- The complete quantitative ladder estimate at this finite stopping tree.
No conditional Pinsker or assumed KL chain rule. -/
theorem terminal_ladder_bound {S : Type*} [Fintype S]
    (t : ContinuationTree A) (h : Valid t) (m : ℝ) (hm : 0 < m)
    (κ : Leaf t → S → ℝ) (hn : ∀ w s, 0 ≤ κ w s)
    (hk : ∀ w, ∑ s, κ w s = 1) :
    finiteKL (leafP t) (leafQ t) = weightedExcess m t / m ∧
      totalVariation (leafP t) (leafQ t) ≤ Real.sqrt (weightedExcess m t/(2*m)) ∧
      2*m*(totalVariation (P01R.interpreted κ (leafP t))
        (P01R.interpreted κ (leafQ t)))^2 ≤ weightedExcess m t ∧
      totalVariation (P01R.interpreted κ (leafP t))
        (P01R.interpreted κ (leafQ t)) ≤ Real.sqrt (weightedExcess m t/(2*m)) := by
  have he : weightedExcess m t = m * finiteKL (leafP t) (leafQ t) := by
    rw [weightedExcess_eq, terminal_KL_chain t h]
  have hprice := ladder_price (leafP t) (leafQ t) κ (leafP_nonneg t h) (leafQ_pos t h)
    (leafP_sum t h) (leafQ_sum t h) hn hk hm he
  have hbase := finite_pinsker (leafP t) (leafQ t)
    (leafP_nonneg t h) (leafQ_pos t h) (leafP_sum t h) (leafQ_sum t h)
  have hbase' : 2*m*(totalVariation (leafP t) (leafQ t))^2 ≤ weightedExcess m t := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hbase hm.le
    nlinarith
  refine ⟨?_, ladder_sqrt_bound _ _ _ (totalVariation_nonneg _ _) hm hbase',
    hprice, ladder_sqrt_bound _ _ _ (totalVariation_nonneg _ _) hm hprice⟩
  rw [he]
  field_simp [hm.ne']

end ContinuationTree

section LanguageTree
variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
open P01R ContinuationTree

/-- On an impossible prefix use q solely to complete a normalized local law.
Its language weight is zero, so it makes no contribution to risk. -/
def naturalNext (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (x : List A) (a : A) : ℝ :=
  if cylP μ Y x = 0 then q x a else contP μ Y x [a]

/- Paper: Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1). -/
theorem naturalNext_mass (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (hn : ∀ ω, 0 ≤ μ ω) (x : List A) (a : A) :
    cylP μ Y x * naturalNext μ Y q x a = cylP μ Y (x ++ [a]) := by
  unfold naturalNext
  split
  · rename_i h
    rw [h, zero_mul]
    exact le_antisymm (cylP_nonneg Y hn _) (by
      have hh := cylP_mono Y hn x [a]
      linarith)
  · rename_i h
    unfold contP
    field_simp [h]

theorem naturalNext_nonneg (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (hn : ∀ ω, 0 ≤ μ ω)
    (hq : ∀ x a, 0 ≤ q x a) (x : List A) (a : A) :
    0 ≤ naturalNext μ Y q x a := by
  unfold naturalNext
  split
  · exact hq x a
  · exact contP_nonneg Y hn x [a]

/- Paper: Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1);
   Lemma 455 "Refinement of the model distribution" (Section 5.2). -/
theorem naturalNext_sum (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (eos : A)
    (hend : ∀ ω, ∃ w, Y ω = w ++ [eos])
    (hq : ∀ x, ∑ a, q x a = 1) (x : List A) (hx : eos ∉ x) :
    ∑ a, naturalNext μ Y q x a = 1 := by
  classical
  by_cases hz : cylP μ Y x = 0
  · simp [naturalNext, hz, hq]
  · simp only [naturalNext, hz, if_false, contP, ← Finset.sum_div]
    rw [← cylP_sum_next μ Y eos hend x hx, div_self hz]

/-- Stop at EOS or after n further symbols; no forced EOS at the horizon. -/
def continuationTree (eos : A) (p q : List A → A → ℝ) :
    ℕ → List A → ContinuationTree A
  | 0, _ => .stop
  | n+1, x => if eos ∈ x then .stop
      else .step (p x) (q x) (fun a => continuationTree eos p q n (x ++ [a]))

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2);
   Lemma 455 "Refinement of the model distribution" (Section 5.2). -/
theorem continuationTree_valid (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (eos : A) (hn : ∀ ω, 0 ≤ μ ω)
    (hend : ∀ ω, ∃ w, Y ω = w ++ [eos])
    (hq : ∀ x a, 0 < q x a) (hq1 : ∀ x, ∑ a, q x a = 1)
    (n : ℕ) (x : List A) :
    Valid (continuationTree eos (naturalNext μ Y q) q n x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    by_cases he : eos ∈ x
    · simp [continuationTree, he, Valid]
    · simp only [continuationTree, he, if_false, Valid]
      exact ⟨naturalNext_nonneg μ Y q hn (fun x a => (hq x a).le) x, hq x,
        naturalNext_sum μ Y q eos hend hq1 x he, hq1 x, fun a => ih (x ++ [a])⟩

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2). -/
/-- True leaf probabilities are precisely cylinder masses divided by the initial
mass when it is positive. Proved without division through zero-mass prefixes. -/
theorem continuationTree_leaf_mass (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (eos : A) (hn : ∀ ω, 0 ≤ μ ω)
    (n : ℕ) (x : List A)
    (w : Leaf (continuationTree eos (naturalNext μ Y q) q n x)) :
    cylP μ Y x * leafP _ w = cylP μ Y (x ++ leafWord _ w) := by
  induction n generalizing x with
  | zero => simp [continuationTree, leafP, leafWord]
  | succ n ih =>
    by_cases he : eos ∈ x
    · revert w
      have ht : continuationTree eos (naturalNext μ Y q) q (n+1) x =
          (ContinuationTree.stop : ContinuationTree A) := by
        simp [continuationTree, he]
      exact (congrArg (fun t : ContinuationTree A => ∀ w : Leaf t,
        cylP μ Y x * leafP t w = cylP μ Y (x ++ leafWord t w)) ht).mpr (by
          intro w
          simp [leafP, leafWord])
    · revert w
      have ht : continuationTree eos (naturalNext μ Y q) q (n+1) x =
          ContinuationTree.step (naturalNext μ Y q x) (q x)
            (fun a => continuationTree eos (naturalNext μ Y q) q n (x ++ [a])) := by
        simp [continuationTree, he]
      apply (congrArg (fun t : ContinuationTree A => ∀ w : Leaf t,
        cylP μ Y x * leafP t w = cylP μ Y (x ++ leafWord t w)) ht).mpr
      intro w
      change cylP μ Y x * (naturalNext μ Y q x w.1 * leafP _ w.2) =
        cylP μ Y (x ++ w.1 :: leafWord _ w.2)
      rw [← mul_assoc, naturalNext_mass μ Y q hn]
      simpa [List.append_assoc] using ih (x ++ [w.1]) w.2

end LanguageTree
end
end LTIntRelease.LTInt.P04
