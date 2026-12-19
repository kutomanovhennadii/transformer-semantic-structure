/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernFiniteReference
import LTIntRelease.Support.Literature.ModernRisk

namespace LTIntRelease.Literature.ModernCausal.FiniteIdeal
open scoped BigOperators
open Classical DenseHeads DenseDecoder FiniteReference ProgramSimulation LocalMaps
noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O] [Nonempty A]

-- A finite input is extended only to use the stream evaluator.
-- Prefix causality makes the extension irrelevant to its actual logits.
def streamOf (p : List A) : ℕ→A :=
  fun j=>(p[j]?).getD (Classical.choice (inferInstance : Nonempty A))

theorem streamOf_get (p : List A) (j : ℕ) (h:j<p.length) :
    streamOf p j=p[j] := by
  unfold streamOf
  rw [List.getElem?_eq_getElem h]
  rfl

theorem content_streamOf (p : List A) :
    content (streamOf p) p.length=p := by
  apply List.ext_getElem
  · exact content_length _ _
  · intro j hj hj'
    simpa [content,List.getElem_ofFn] using streamOf_get p j hj'

def listLogits {d : ℕ} (M : Model (Option A) O d) (p : List A) : O→ℝ :=
  logits M (bosStream (streamOf p)) p.length

theorem listLogits_content {d : ℕ} (M : Model (Option A) O d) (s : ℕ→A) (i : ℕ) :
    listLogits M (content s i)=logits M (bosStream s) i := by
  unfold listLogits
  rw [content_length]
  funext b
  apply model_prefix_causal M
  intro j hj
  cases j with
  | zero=>rfl
  | succ j=>
    change some (streamOf (content s i) j)=some (s j)
    have ht:j<(content s i).length := by rw [content_length]; omega
    rw [streamOf_get _ _ ht]
    simp [content,List.getElem_ofFn]

def tableBound (D : Finset (List A)) : ℕ := max 1 (D.sup List.length)
theorem table_valid (D : Finset (List A)) (hD:∀ p∈D,0<p.length) :
    ValidTable D (tableBound D) := by
  intro p hp
  exact ⟨hD p hp,(Finset.le_sup (f:=List.length) hp).trans (le_max_right _ _)⟩

-- Explicit four-block witness, not arbitrary finite-class best fit.
-- Resource dimensions depend on the finite table; no claim for a preassigned
-- resource budget or that a trained real endpoint uses these weights.
theorem finite_table_reference (D : Finset (List A)) (hD:∀ p∈D,0<p.length)
    (f : List A→O) (g : A→O) (ε : ℝ) (he:0<ε) :
    ∃ m : ℕ,∃ γ : ℝ,0<γ ∧
      ∀ p∈D,Margin (listLogits
        (compileModel (refProgram D (table_valid D hD) f g)
          (embedding (O:=O) (tableBound D))
          (fun b=>regIndex A O (tableBound D) (outReg b)) ε he m) p) (f p) γ := by
  obtain ⟨m,γ,hγ,hm⟩ := finite_reference D (table_valid D hD) f g ε he
  refine ⟨m,γ,hγ,?_⟩
  intro p hp
  have h := hm (streamOf p) p.length (hD p hp)
  change Margin (listLogits
    (compileModel (refProgram D (table_valid D hD) f g)
      (embedding (O:=O) (tableBound D))
      (fun b=>regIndex A O (tableBound D) (outReg b)) ε he m) p)
    (referenceTarget D f g (streamOf p) p.length) γ at h
  unfold referenceTarget at h
  rw [content_streamOf,if_pos hp] at h
  exact h

def strictWinner {O : Type} (z : O→ℝ) (a : O) : Prop :=
  ∀ b,b≠a→z b<z a

theorem margin_strict {O : Type} (z : O→ℝ) (a : O) (γ : ℝ)
    (hγ:0<γ) (h:Margin z a γ) : strictWinner z a := by
  intro b hb
  linarith [h b hb]

theorem unique_winner {O : Type} (z : O→ℝ) (a b : O)
    (ha:strictWinner z a) (hb:strictWinner z b) : a=b := by
  by_contra h
  linarith [ha b (Ne.symm h),hb a h]

-- A finite reference exists with an exact strict next-token winner.
theorem finite_ideal_exists (D : Finset (List A)) (hD:∀ p∈D,0<p.length)
    (f : List A→O) (g : A→O) (ε : ℝ) (he:0<ε) :
    ∃ d : ℕ,∃ M : Model (Option A) O d, M.depth=4 ∧
      (∀ i,M.pos i=fun _=>0) ∧
      ∃ γ : ℝ,0<γ ∧∀ p∈D,Margin (listLogits M p) (f p) γ := by
  obtain ⟨m,γ,hγ,hm⟩ := finite_table_reference D hD f g ε he
  refine ⟨dim A O (tableBound D)+1,
    compileModel (refProgram D (table_valid D hD) f g)
      (embedding (O:=O) (tableBound D))
      (fun b=>regIndex A O (tableBound D) (outReg b)) ε he m,
    rfl,fun _=>rfl,γ,hγ,hm⟩

-- Scaling an untied linear readout preserves architecture and hidden states.
-- For compiled references the readout remains final RMSNorm followed by
-- an affine map with scaled weights (zero bias).
def scaleModel {d : ℕ} (M : Model (Option A) O d) (c : ℝ) : Model (Option A) O d :=
  {M with readout:=fun a=>scale c (M.readout a)}

theorem scaled_states {d : ℕ} (M : Model (Option A) O d) (c : ℝ)
    (s : ℕ→Option A) (l : ℕ) :
    states (scaleModel M c) s l=states M s l := by
  induction l with
  | zero=>rfl
  | succ l ih=>
    by_cases hl:l<M.depth
    · rw [states,dif_pos (show l<(scaleModel M c).depth from hl),ih,states,dif_pos hl]
      rfl
    · rw [states,dif_neg (show ¬l<(scaleModel M c).depth from hl),ih,states,dif_neg hl]

theorem scaled_logits {d : ℕ} (M : Model (Option A) O d) (c : ℝ)
    (p : List A) (a : O) : listLogits (scaleModel M c) p a=c*listLogits M p a := by
  unfold listLogits logits
  rw [show (scaleModel M c).depth=M.depth from rfl,scaled_states]
  rfl

theorem scale_margin {d : ℕ} (M : Model (Option A) O d) (c : ℝ) (hc:0<c)
    (p : List A) (a : O) (γ : ℝ) (h:Margin (listLogits M p) a γ) :
    Margin (listLogits (scaleModel M c) p) a (c*γ) := by
  intro b hb
  rw [scaled_logits,scaled_logits,←mul_sub]
  exact mul_le_mul_of_nonneg_left (h b hb) hc.le

-- Actual finite-domain loss can be made uniformly small by scaling the
-- readout. This is not probability exactly one at finite logits.
theorem finite_prob_approx [Nonempty O] (D : Finset (List A))
    (hD:∀ p∈D,0<p.length) (f : List A→O) (g : A→O)
    (ε : ℝ) (he:0<ε) (η : ℝ) (hη:0<η) :
    ∃ d : ℕ,∃ M : Model (Option A) O d,∀ p∈D,
      1-η<Stochastic.softmax (listLogits M p) (f p) := by
  obtain ⟨d,M,_,_,γ,hγ,hM⟩ := finite_ideal_exists D hD f g ε he
  let K : ℝ := Fintype.card O
  let c := (K/η+1)/γ
  have hc:0<c := by dsimp [c,K]; positivity
  have hcg:c*γ=K/η+1 := by unfold c; field_simp [ne_of_gt hγ]; ring
  refine ⟨d,scaleModel M c,?_⟩
  intro p hp
  have hm := scale_margin M c hc p (f p) γ (hM p hp)
  have herror := Risk.softmax_error_bound _ _ _ hm
  have h1 : K<η*Real.exp (c*γ) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*γ)) hη.le
    have hh : η*(K/η+1)=K+η := by field_simp [ne_of_gt hη] <;> ring
    have h4 : η*(c*γ+1)=K+2*η := by rw [hcg]; linarith [hh]
    linarith [h,h4,hη]
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-(c*γ)))
  have heq : Real.exp (-(c*γ))*Real.exp (c*γ)=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [show Real.exp (-(c*γ))*(η*Real.exp (c*γ))=η from by
    rw [mul_left_comm,heq,mul_one]] at h2
  dsimp [K] at h2
  linarith

-- A canonical finite trajectory is forced if every teacher-forced prefix
-- is in the fitted table. This is ordinary next-token generation.
def Canonical {A : Type} (Z : List A→A→ℝ) : List A→List A→Prop
  | _,[]=>True
  | p,a::ys=>strictWinner (Z p) a ∧ Canonical Z (p++[a]) ys
def Follows {A : Type} (next : List A→A) : List A→List A→Prop
  | _,[]=>True
  | p,a::ys=>next p=a ∧ Follows next (p++[a]) ys

theorem canonical_follows {A : Type} (Z : List A→A→ℝ) (next : List A→A)
    (hnext:∀ p b,Z p b≤Z p (next p)) (p ys : List A) (h:Canonical Z p ys) :
    Follows next p ys := by
  induction ys generalizing p with
  | nil=>trivial
  | cons a ys ih=>
    refine ⟨?_,ih (p++[a]) h.2⟩
    by_contra hn
    have hh := h.1 (next p) hn
    exact (not_lt_of_ge (hnext p a)) hh

end
end LTIntRelease.Literature.ModernCausal.FiniteIdeal
