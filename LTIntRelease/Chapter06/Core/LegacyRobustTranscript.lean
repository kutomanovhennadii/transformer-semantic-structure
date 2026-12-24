/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 842. -/
import LTIntRelease.Chapter06.Core.LegacyRobustQueryCover

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Construction

variable {Ω X K : Type*} [Fintype X] [DecidableEq X]

variable {Y Q : ℕ → Type*} [∀ j, PseudoMetricSpace (Y j)]

abbrev RHist (K X : Type*) (j : ℕ) := Fin j → X → K

abbrev PortHist (Y : ℕ → Type*) (j : ℕ) := (i : Fin j) → Y i.val

structure RobustHistoryPlan (fiber : Ω → Prop) {j : ℕ}
    (read : Ω → Q j → Y j) (q : X → Q j) (eps : ℝ) where
  reps : Finset X
  assign : X → {x // x ∈ reps}
  cover : ∀ x, historyNear fiber read (eps/2) (q x) (q (assign x).val)
  separate : ∀ x ∈ reps, ∀ y ∈ reps, x ≠ y →
    ∃ w, fiber w ∧ eps/2 < dist (read w (q x)) (read w (q y))

def chooseHistoryPlan (fiber : Ω → Prop) {j : ℕ}
    (read : Ω → Q j → Y j) (q : X → Q j) (eps : ℝ) (he : 0 ≤ eps) :
    RobustHistoryPlan fiber read q eps := by
  classical
  let h := history_query_pack fiber read q (eps/2)
    (div_nonneg he (by norm_num)) (univ : Finset X)
  let P := Classical.choose h
  have hspec := Classical.choose_spec h
  let chooseFor (x : X) := Classical.choose (hspec.2.2 x (mem_univ x))
  have hs (x : X) := Classical.choose_spec (hspec.2.2 x (mem_univ x))
  exact ⟨P,fun x=>⟨chooseFor x,(hs x).1⟩,fun x=>(hs x).2,hspec.2.1⟩

variable (q : ∀ j, X → PortHist Y j → Q j)

variable (read : ∀ j, Ω → Q j → Y j)

variable (center : ∀ j,K → Y j)

variable (eps : ℕ → ℝ) (he : ∀ j,0 ≤ eps j)

def reconstructedQuery (j : ℕ) (t : RHist K X j) (x : X) : Q j :=
  q j x (fun i=>center i.val (t i x))

def roundPlan (j : ℕ) (T : Ω → RHist K X j) (t : RHist K X j) :=
  chooseHistoryPlan (fun w=>T w=t) (read j)
    (reconstructedQuery q center j t) (eps j) (he j)

variable (cap : ℕ → ℕ) (quant : ∀ j,Y j → Fin (cap j))

variable (decode : ∀ j,Fin (cap j) → K)

-- Recursion is on the complete tables across all worlds. Thus the plan
-- depends only on the previous tables and the reached history, not the
-- private world except through the actual representative answers.

def codedRobustTables (j : ℕ) : Ω → X → K :=
  let T : Ω → RHist K X j :=
    fun w i=>codedRobustTables i.val w
  fun w x=>
    let P := roundPlan q read center eps he j T (T w)
    decode j (quant j (read j w (reconstructedQuery q center j (T w)
      (P.assign x).val)))
termination_by j
decreasing_by exact i.isLt

end Construction

section Error

variable {Ω X K : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
  [Fintype K] [DecidableEq K]

variable {Y Q : ℕ → Type*} [∀ j,PseudoMetricSpace (Y j)]
  [∀ j,PseudoMetricSpace (Q j)]

variable (q : ∀ j, X → PortHist Y j → Q j) (read : ∀ j, Ω → Q j → Y j)
  (center : ∀ j,K → Y j) (eps : ℕ → ℝ) (he : ∀ j,0 < eps j)
  (cap : ℕ → ℕ) (quant : ∀ j,Y j → Fin (cap j)) (decode : ∀ j,Fin (cap j) → K)
  (natural : ∀ j,Ω → X → Y j)

local notation "S" => codedRobustTables q read center eps (fun j => le_of_lt (he j)) cap quant decode

def naturalHistory (j : ℕ) (w : Ω) (x : X) : PortHist Y j :=
  fun i=>natural i.val w x

def inTube (j : ℕ) (v : Ω) (x : X) (z : PortHist Y j) : Prop :=
  ∀ i,dist (natural i.val v x) (z i) ≤ eps i.val

-- M_j is uniform over the world of the reader w, even when v is
-- a different natural world whose query is to be transferred.

theorem codedRobustTables_entropy
    (mu : Ω → ℝ) (hmu : ∀ w,0 ≤ mu w)
    (hcap : ∀ j,0 < cap j) (c : ℕ → ℝ)
    (hc : ∀ j,Real.log (cap j:ℝ) ≤ c j*Real.log 2) (j : ℕ) :
    conditionalEnt mu (S j) (pre S j) ≤
      ∑ t,prb mu (pre S j) t*
        (((roundPlan q read center eps (fun j=>(he j).le) j (pre S j) t).reps.card:ℝ)*
          c j*Real.log 2) := by
  classical
  apply robust_round_entropy mu hmu (pre S j) (S j)
    (fun t=>(roundPlan q read center eps (fun j=>(he j).le) j (pre S j) t).reps)
    (fun t=>(roundPlan q read center eps (fun j=>(he j).le) j (pre S j) t).assign)
    (cap j) (hcap j)
    (fun t k w=>quant j (read j w (reconstructedQuery q center j t k.val)))
    (fun _=>decode j)
  · intro w x
    rw [codedRobustTables]
    rfl
  · exact hc j

-- Signs are decoded from the actual reconstruction at the requested
-- address. The bad-margin mass is the one bounded by the NLL estimate.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem actual_F2_from_margin
    (mu : Ω → ℝ) (hmu : ∀ w,0 ≤ mu w) (h1 : ∑ w,mu w=1)
    (m J : ℕ) (hm : 0< m) (address : ℕ→X) (B : ℕ→Ω→Bool)
    (hunif : ∀ b : Fin m→Bool,prb mu (pre B m) b=1/(2:ℝ)^m)
    (hcap : ∀ j,0 < cap j) (c : ℕ→ℝ)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (out : X → PortHist Y J → ℝ) (L : ℕ→ℝ) (hL : ∀ j,0≤L j)
    (gamma : ℝ) (hbudget : ∑ i : Fin J,L i.val*eps i.val < gamma)
    (herror : ∀ j<J, ∀ w x,dist (natural j w x) (center j (S j w x)) ≤ eps j)
    (hout : ∀ w x z,inTube eps natural J w x z →
      |out x (naturalHistory natural J w x)-out x z| ≤
        ∑ i : Fin J,L i.val*dist (natural i.val w x) (z i))
    (E : ℝ) (hE : E≤1/2)
    (hmargin : (∑ i∈range m,prb mu
      (fun w=>decide ((if B i w then 1 else -1) *
        out (address i) (naturalHistory natural J w (address i)) ≤ gamma)) true)/(m:ℝ)≤E) :
    (m:ℝ)*(1-binaryEntropyNats E/Real.log 2) ≤
      ∑ j∈range J,c j*∑ t,prb mu (pre S j) t*
        ((roundPlan q read center eps (fun j=>(he j).le) j (pre S j) t).reps.card:ℝ) := by
  classical
  let guess : ℕ→RHist K X J→Bool := fun i t=>
    decide (0≤out (address i) (fun k=>center k.val (t k (address i))))
  have hgood (i : ℕ) (w : Ω) :
      |out (address i) (naturalHistory natural J w (address i)) -
        out (address i) (fun k=>center k.val (pre S J w k (address i)))| < gamma := by
    have ht : inTube eps natural J w (address i)
      (fun k=>center k.val (pre S J w k (address i))) :=
      fun k=>herror k.val k.isLt w (address i)
    apply ((hout w (address i) _ ht).trans _).trans_lt hbudget
    exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (ht k) (hL k.val))
  have herr (i : ℕ) : prb mu (fun w=>decide (B i w≠guess i (pre S J w))) true ≤
      prb mu (fun w=>decide ((if B i w then 1 else -1)*
        out (address i) (naturalHistory natural J w (address i))≤gamma)) true := by
    unfold prb
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq] at hw ⊢
      by_contra hn
      push_neg at hn
      have ha := abs_lt.mp (hgood i w)
      cases hb : B i w <;> simp [guess,hb] at hw hn <;> linarith
    · exact fun w _ _=>hmu w
  have hE' : (∑ i∈range m,prb mu
      (fun w=>decide (B i w≠guess i (pre S J w))) true)/(m:ℝ)≤E :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>herr i))
      (by positivity)).trans hmargin
  have hlow := index_transcript_lower mu hmu h1 m hm B hunif (pre S J) guess E hE hE'
  have hupper := Finset.sum_le_sum (s:=range J)
    (fun j _=>codedRobustTables_entropy q read center eps he cap quant decode mu hmu hcap c hc j)
  rw [← ent_sequence_chain mu S h1 J] at hupper
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  apply hlow.trans
  apply (div_le_iff₀ hlog).mpr
  apply hupper.trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  ring

end Error

end

end LTIntRelease.LTInt.P05

