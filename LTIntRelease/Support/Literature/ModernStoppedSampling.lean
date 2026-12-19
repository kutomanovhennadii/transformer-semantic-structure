/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernAutoregressive
import LTIntRelease.Support.Literature.ModernTail

namespace LTIntRelease.Literature.ModernCausal.StoppedSampling
open scoped BigOperators
open Classical Hardy Tail Stochastic Autoregressive
noncomputable section

-- Keep the same finite-path Fintype instance throughout all sums.
local instance {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

def budgetTail {A : Type*} {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (i : ℕ) : ℝ :=
  (Real.exp 1)^2*(sensitivityBudget C/τ)^2*tailBound (C.depth-1) i

theorem budgetTail_nonneg {A : Type*} {Z : Logits A A}
    (C : RecurrenceCertificate Z) (τ : ℝ) (i : ℕ) :
    0≤budgetTail C τ i := by
  unfold budgetTail
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (tailBound_nonneg _ _)

theorem finite_cost_le_tail {A : Type*} {Z : Logits A A}
    (C : RecurrenceCertificate Z) (τ : ℝ) (i n : ℕ) :
    2*(∑ t∈Finset.range n,
      (Real.exp 1)^2*(scaledEnvelope C τ (i+t))^2/2)≤budgetTail C τ i := by
  have he : ∀ t,2*((Real.exp 1)^2*(scaledEnvelope C τ (i+t))^2/2)=
      ((Real.exp 1)^2*(sensitivityBudget C/τ)^2)*envelope (C.depth-1) (i+t)^2 := by
    intro t
    unfold scaledEnvelope
    ring
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (squared_envelope_tail _ _ _) (by positivity)

theorem budgetTail_vanishes {A : Type*} {Z : Logits A A}
    (C : RecurrenceCertificate Z) (τ : ℝ) :
    Vanishes (budgetTail C τ) :=
  vanish_scale _ _ (tailBound_vanishes (C.depth-1))

theorem finite_success_tail {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ n : ℕ,∀ E F : Finset (Path A n),Disjoint E F→
        min (eventMass (pathMass (sampledKernel Z τ stop absorb p) n []) E)
          (eventMass (pathMass (sampledKernel Z τ stop absorb q) n []) F)≤
        (1+Real.sqrt (budgetTail C τ (lastIndex p)))/2 := by
  obtain ⟨k,hk⟩ := sampled_success_finite C τ hτ stop absorb
  refine ⟨k,?_⟩
  intro p q j he hi n E F hd
  have h := hk p q j he hi n E F hd
  have hs := Real.sqrt_le_sqrt (finite_cost_le_tail C τ (lastIndex p) n)
  linarith

-- Prefix through first stopping token (including EOS); once it exists it
-- is invariant under appending more tokens. No prompt-dependent extraction.
def firstStopped {A : Type*} (stop : A→Bool) : List A→Option (List A)
  | []=>none
  | a::w=>if stop a then some [a] else (firstStopped stop w).map (List.cons a)

theorem firstStopped_stable {A : Type*} (stop : A→Bool)
    (h w u : List A) (hs:firstStopped stop h=some u) :
    firstStopped stop (h++w)=some u := by
  induction h generalizing u with
  | nil=>simp [firstStopped] at hs
  | cons a h ih=>
    by_cases ha:stop a=true
    · simp [firstStopped,ha] at hs ⊢
      exact hs
    · simp only [firstStopped,ha,if_false] at hs
      cases hh:firstStopped stop h with
      | none=>simp [hh] at hs
      | some v=>
        have he:a::v=u := by simpa [hh] using hs
        subst u
        simp [firstStopped,ha,ih v hh]

def pathList {A : Type*} : (n : ℕ)→Path A n→List A
  | 0,_=>[]
  | n+1,w=>w.1::pathList n w.2

def successIndicator {A Y : Type*} [DecidableEq Y]
    (stop : A→Bool) (extract : List A→Y) (y : Y) (h : List A) : ℝ :=
  if (firstStopped stop h).map extract=some y then 1 else 0

theorem successIndicator_bounds {A Y : Type*} [DecidableEq Y]
    (stop : A→Bool) (extract : List A→Y) (y : Y) (h : List A) :
    0≤successIndicator stop extract y h ∧ successIndicator stop extract y h≤1 := by
  unfold successIndicator
  split <;> norm_num

theorem successIndicator_mono {A Y : Type*} [DecidableEq Y]
    (stop : A→Bool) (extract : List A→Y) (y : Y) (h w : List A) :
    successIndicator stop extract y h≤successIndicator stop extract y (h++w) := by
  unfold successIndicator
  by_cases hh:(firstStopped stop h).map extract=some y
  · rw [if_pos hh]
    cases he:firstStopped stop h with
    | none=>simp [he] at hh
    | some v=>
      have hv := firstStopped_stable stop h w v he
      have hmap : (firstStopped stop (h++w)).map extract=some y := by rwa [hv,←he]
      rw [if_pos hmap]
  · rw [if_neg hh]
    split <;> norm_num

def successEvent {A Y : Type*} [Fintype A] [DecidableEq Y]
    (stop : A→Bool) (extract : List A→Y) (y : Y) (n : ℕ) (h : List A) :
    Finset (Path A n) :=
  Finset.univ.filter (fun w=>(firstStopped stop (h++pathList n w)).map extract=some y)

theorem successEvents_disjoint {A Y : Type*} [Fintype A] [DecidableEq Y]
    (stop : A→Bool) (extract : List A→Y) (y z : Y) (hyz:y≠z) (n : ℕ)
    (h : List A) :
    Disjoint (successEvent stop extract y n h) (successEvent stop extract z n h) := by
  apply Finset.disjoint_left.mpr
  intro w hw hz
  have h1 := (Finset.mem_filter.mp hw).2
  have h2 := (Finset.mem_filter.mp hz).2
  exact hyz (Option.some.inj (h1.symm.trans h2))

def successMass {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (stop : A→Bool) (extract : List A→Y) (y : Y) :
    ℕ→List A→ℝ
  | 0,h=>successIndicator stop extract y h
  | n+1,h=>∑ a,k h a*successMass k stop extract y n (h++[a])

theorem successMass_bounds {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (hk:NormalKernel k) (stop : A→Bool)
    (extract : List A→Y) (y : Y) (n : ℕ) (h : List A) :
    0≤successMass k stop extract y n h ∧ successMass k stop extract y n h≤1 := by
  induction n generalizing h with
  | zero=>exact successIndicator_bounds _ _ _ _
  | succ n ih=>
    constructor
    · exact Finset.sum_nonneg (fun a _=>mul_nonneg ((hk h).1 a) (ih (h++[a])).1)
    · change (∑ a,k h a*successMass k stop extract y n (h++[a]))≤1
      rw [←(hk h).2]
      exact Finset.sum_le_sum (fun a _=>by
        simpa using mul_le_mul_of_nonneg_left (ih (h++[a])).2 ((hk h).1 a))

theorem successMass_succ_mono {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (hk:NormalKernel k) (stop : A→Bool)
    (extract : List A→Y) (y : Y) (n : ℕ) (h : List A) :
    successMass k stop extract y n h≤successMass k stop extract y (n+1) h := by
  induction n generalizing h with
  | zero =>
    change successIndicator stop extract y h≤
      ∑ a,k h a*successIndicator stop extract y (h++[a])
    calc
      _ = ∑ a,k h a*successIndicator stop extract y h := by
        rw [←Finset.sum_mul,(hk h).2,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left
        (successIndicator_mono _ _ _ _ _) ((hk h).1 a))
  | succ n ih=>
    exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left
      (ih (h++[a])) ((hk h).1 a))

theorem successMass_mono {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (hk:NormalKernel k) (stop : A→Bool)
    (extract : List A→Y) (y : Y) (h : List A) :
    Monotone (fun n=>successMass k stop extract y n h) := by
  exact monotone_nat_of_le_succ (fun n=>successMass_succ_mono k hk stop extract y n h)

theorem successMass_expectation {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (stop : A→Bool) (extract : List A→Y) (y : Y)
    (n : ℕ) (h : List A) :
    successMass k stop extract y n h=
      ∑ w : Path A n,pathMass k n h w*successIndicator stop extract y (h++pathList n w) := by
  induction n generalizing h with
  | zero=>
    change successIndicator stop extract y h=
      ∑ _ : PUnit,1*successIndicator stop extract y (h++[])
    simp
  | succ n ih=>
    change (∑ a,k h a*successMass k stop extract y n (h++[a]))=
      ∑ w : A×Path A n,(k h w.1*pathMass k n (h++[w.1]) w.2)*
        successIndicator stop extract y (h++w.1::pathList n w.2)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [List.append_assoc,mul_assoc]

theorem successMass_event {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (stop : A→Bool) (extract : List A→Y) (y : Y)
    (n : ℕ) (h : List A) :
    successMass k stop extract y n h=
      eventMass (pathMass k n h) (successEvent stop extract y n h) := by
  rw [successMass_expectation]
  unfold eventMass successEvent successIndicator
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp_all

-- Eventual stopped success = increasing supremum of finite-horizon successes.
-- Nontermination contributes zero. This definition agrees with the standard
-- countable union of stopped events by continuity from below.
def eventualSuccess {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (stop : A→Bool) (extract : List A→Y) (y : Y) : ℝ :=
  sSup (Set.range (fun n=>successMass k stop extract y n []))

theorem eventual_range_bounded {A Y : Type*} [Fintype A] [DecidableEq Y]
    (k : Kernel A) (hk:NormalKernel k) (stop : A→Bool)
    (extract : List A→Y) (y : Y) :
    BddAbove (Set.range (fun n=>successMass k stop extract y n [])) := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (successMass_bounds k hk stop extract y n []).2

-- Main stochastic obstruction for any common EOS/extraction, no uniform margin.
theorem stopped_sampling_bound {A Y : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    [DecidableEq Y] {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A) (extract : List A→Y) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ y z : Y,y≠z→
      min (eventualSuccess (sampledKernel Z τ stop absorb p) stop extract y)
        (eventualSuccess (sampledKernel Z τ stop absorb q) stop extract z)≤
        (1+Real.sqrt (budgetTail C τ (lastIndex p)))/2 := by
  -- Universe fix: Path carries a second, otherwise free universe
  -- level, and this statement does not mention paths; fix that level to 0
  -- inside the proof so that Path A n lives in the universe of A.
  obtain ⟨k,hk⟩ := finite_success_tail.{_,0} C τ hτ stop absorb
  refine ⟨k,?_⟩
  intro p q j he hi y z hyz
  let P := sampledKernel Z τ stop absorb p
  let Q := sampledKernel Z τ stop absorb q
  have hP := sampled_normalized Z τ stop absorb p
  have hQ := sampled_normalized Z τ stop absorb q
  let B := (1+Real.sqrt (budgetTail C τ (lastIndex p)))/2
  have hfinite : ∀ n,min (successMass P stop extract y n [])
      (successMass Q stop extract z n [])≤B := by
    intro n
    rw [successMass_event,successMass_event]
    exact hk p q j he hi n _ _ (successEvents_disjoint stop extract y z hyz n [])
  by_contra hn
  have hlt : B< min (eventualSuccess P stop extract y) (eventualSuccess Q stop extract z) :=
    lt_of_not_ge hn
  have hp : B<eventualSuccess P stop extract y := hlt.trans_le (min_le_left _ _)
  have hq : B<eventualSuccess Q stop extract z := hlt.trans_le (min_le_right _ _)
  obtain ⟨m,hm⟩ : ∃ m,B<successMass P stop extract y m [] := by
    by_contra h
    push_neg at h
    have hB : eventualSuccess P stop extract y≤B := by
      refine csSup_le ⟨_,0,rfl⟩ ?_
      rintro _ ⟨n,rfl⟩
      exact h n
    linarith
  obtain ⟨n,hn'⟩ : ∃ n,B<successMass Q stop extract z n [] := by
    by_contra h
    push_neg at h
    have hB : eventualSuccess Q stop extract z≤B := by
      refine csSup_le ⟨_,0,rfl⟩ ?_
      rintro _ ⟨l,rfl⟩
      exact h l
    linarith
  have h1 := hm.trans_le (successMass_mono P hP stop extract y [] (le_max_left m n))
  have h2 := hn'.trans_le (successMass_mono Q hQ stop extract z [] (le_max_right m n))
  exact (not_lt_of_ge (hfinite (max m n))) (lt_min h1 h2)

theorem stopped_sampling_asymptotic {A Y : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    [DecidableEq Y] {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A) (extract : List A→Y)
    (ε : ℝ) (hε:0<ε) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ y z : Y,y≠z→
        min (eventualSuccess (sampledKernel Z τ stop absorb p) stop extract y)
          (eventualSuccess (sampledKernel Z τ stop absorb q) stop extract z)≤1/2+ε := by
  obtain ⟨k,hk⟩ := stopped_sampling_bound C τ hτ stop absorb extract
  obtain ⟨m,hm⟩ := budgetTail_vanishes C τ (4*ε^2) (by positivity)
  refine ⟨max k m,?_⟩
  intro p q j he hi y z hyz
  have h1 := hk p q j he ((le_max_left _ _).trans hi) y z hyz
  have h2 := (le_abs_self (budgetTail C τ (lastIndex p))).trans_lt
    (hm _ ((le_max_right _ _).trans hi))
  have h3 := Real.sq_sqrt (budgetTail_nonneg C τ (lastIndex p))
  have h4 : Real.sqrt (budgetTail C τ (lastIndex p))≤2*ε := by
    by_contra hn
    have hh : 2*ε<Real.sqrt (budgetTail C τ (lastIndex p)) := lt_of_not_ge hn
    nlinarith [mul_pos (sub_pos.mpr hh)
      (show 0<Real.sqrt (budgetTail C τ (lastIndex p))+2*ε by positivity)]
  linarith

end
end LTIntRelease.Literature.ModernCausal.StoppedSampling
