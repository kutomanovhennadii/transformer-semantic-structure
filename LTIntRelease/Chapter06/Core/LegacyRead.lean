/- Formation and reuse of semantic structures.
In the paper: Appendix G.3.
Related paper statements: Proposition 820, Proposition 821, Proposition 822, Proposition 828,
  Corollary 829. -/
import LTIntRelease.Chapter04.Core.OperationalTransfer

import LTIntRelease.Chapter02.Revised.Masses

import LTIntRelease.Chapter02.Revised.Ident

import LTIntRelease.Chapter02.Revised.Recognition

import LTIntRelease.Chapter02.Revised.LateContrast

import LTIntRelease.Chapter03.Core.Attention

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators

noncomputable section

section Transfer

variable {Y : Type*} [PseudoMetricSpace Y]

variable (S : ℕ→Type*) (T : ∀ j,S j→S (j+1)) (R : ∀ j,S j→Y)

/- Paper: Proposition 820 "Residual observation" (Appendix G.3). -/
theorem readerFactor_transport (hR : ∀ j a,R j a=R (j+1) (T j a))
    (j : ℕ) (a b : S j) :
    (R j a=R j b ↔ R (j+1) (T j a)=R (j+1) (T j b)) ∧
    dist (R j a) (R j b)=dist (R (j+1) (T j a)) (R (j+1) (T j b)) := by
  rw [hR j a,hR j b]
  exact ⟨Iff.rfl,rfl⟩

-- The factor is its actual response image, not a chosen new decoder.

/- Paper: Proposition 820 "Residual observation" (Appendix G.3). -/
theorem readerFactor_image_inclusion (hR : ∀ j a,R j a=R (j+1) (T j a)) (j : ℕ) :
    Set.range (R j) ⊆ Set.range (R (j+1)) := by
  rintro y ⟨a,rfl⟩
  exact ⟨T j a,(hR j a).symm⟩

/- Paper: Proposition 820 "Residual observation" (Appendix G.3). -/
theorem readerFactor_defect_chain (hR : ∀ j a,R j a=R (j+1) (T j a))
    (A : ∀ j,S j→S j) (x : ∀ j,S j)
    (hx : ∀ j,x (j+1)=T j (x j)) (n : ℕ) :
    dist (R 0 (A 0 (x 0))) (R n (A n (x n))) ≤
      ∑ j∈range n,dist (R (j+1) (T j (A j (x j))))
        (R (j+1) (A (j+1) (T j (x j)))) := by
  have ht := LTIntRelease.LTInt.P03.operationalDefect_telescope
    (fun j=>R j (A j (x j))) n
  apply ht.trans_eq
  apply Finset.sum_congr rfl
  intro j hj
  rw [hR j (A j (x j)),hx j]

end Transfer

section ContextMetric

variable {Q : Type*} [Fintype Q] (U Y : Q→Type*)
  [∀ q,Fintype (U q)] [∀ q,PseudoMetricSpace (Y q)]

variable (O : ∀ q,U q→Y q)

variable (Step : ∀ q t,(U q→U t)→Prop)

-- U contains the totalized inadmissibility symbol when required.
-- A step is a fixed actual marked operation with all side arguments.

inductive TypedContext : ∀ q t,(U q→U t)→Prop
  | ident (q : Q) : TypedContext q q id
  | pre {q t v : Q} {f : U q→U t} {g : U t→U v} :
      Step q t f → TypedContext t v g → TypedContext q v (g ∘ f)

def contextDistances (q : Q) (a b : U q) : Set ℝ :=
  {d | ∃ t, ∃ f : U q→U t,TypedContext U Step q t f ∧
      d=dist (O t (f a)) (O t (f b))}

theorem contextDistances_nonempty (q : Q) (a b : U q) :
    (contextDistances U Y O Step q a b).Nonempty :=
  ⟨dist (O q a) (O q b),q,id,TypedContext.ident q,rfl⟩

theorem contextDistances_bdd (q : Q) (a b : U q) :
    BddAbove (contextDistances U Y O Step q a b) := by
  classical
  let allD := Set.range (fun z : Σ t,U t×U t=>
    dist (O z.1 z.2.1) (O z.1 z.2.2))
  have hf : allD.Finite := Set.finite_range _
  apply hf.bddAbove.mono
  rintro d ⟨t,f,hf,rfl⟩
  exact ⟨⟨t,(f a,f b)⟩,rfl⟩

def contextPseudoDist (q : Q) (a b : U q) : ℝ :=
  sSup (contextDistances U Y O Step q a b)

theorem context_distance_le (q t : Q) (f : U q→U t)
    (hf : TypedContext U Step q t f) (a b : U q) :
    dist (O t (f a)) (O t (f b))≤contextPseudoDist U Y O Step q a b :=
  le_csSup (contextDistances_bdd U Y O Step q a b) ⟨t,f,hf,rfl⟩

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoDist_nonneg (q : Q) (a b : U q) :
    0≤contextPseudoDist U Y O Step q a b :=
  dist_nonneg.trans (context_distance_le U Y O Step q q id
    (TypedContext.ident q) a b)

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoDist_self (q : Q) (a : U q) :
    contextPseudoDist U Y O Step q a a=0 := by
  apply le_antisymm _ (contextPseudoDist_nonneg U Y O Step q a a)
  apply csSup_le (contextDistances_nonempty U Y O Step q a a)
  rintro d ⟨t,f,hf,rfl⟩
  simp

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoDist_comm (q : Q) (a b : U q) :
    contextPseudoDist U Y O Step q a b=contextPseudoDist U Y O Step q b a := by
  unfold contextPseudoDist
  congr 1
  ext d
  constructor <;> rintro ⟨t,f,hf,hd⟩ <;> exact ⟨t,f,hf,hd.trans (dist_comm _ _)⟩

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoDist_triangle (q : Q) (a b c : U q) :
    contextPseudoDist U Y O Step q a c≤
      contextPseudoDist U Y O Step q a b+contextPseudoDist U Y O Step q b c := by
  apply csSup_le (contextDistances_nonempty U Y O Step q a c)
  rintro d ⟨t,f,hf,rfl⟩
  exact (dist_triangle _ (O t (f b)) _).trans
    (add_le_add (context_distance_le U Y O Step q t f hf a b)
      (context_distance_le U Y O Step q t f hf b c))

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoDist_step (q t : Q) (f : U q→U t)
    (hf : Step q t f) (a b : U q) :
    contextPseudoDist U Y O Step t (f a) (f b)≤
      contextPseudoDist U Y O Step q a b := by
  apply csSup_le (contextDistances_nonempty U Y O Step t (f a) (f b))
  rintro d ⟨v,g,hg,rfl⟩
  exact context_distance_le U Y O Step q v (g∘f) (TypedContext.pre hf hg) a b

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoMetric_minimal
    (D : ∀ q,U q→U q→ℝ)
    (hO : ∀ q a b,dist (O q a) (O q b)≤D q a b)
    (hStep : ∀ q t f,Step q t f→∀ a b,D t (f a) (f b)≤D q a b)
    (q : Q) (a b : U q) :
    contextPseudoDist U Y O Step q a b≤D q a b := by
  have hctx : ∀ q t f,TypedContext U Step q t f→∀ a b,
      dist (O t (f a)) (O t (f b))≤D q a b := by
    intro q t f hf
    induction hf with
    | ident q => exact hO q
    | @pre q t v f g hfg hg ih =>
      intro a b
      exact (ih (f a) (f b)).trans (hStep q t f hfg a b)
  apply csSup_le (contextDistances_nonempty U Y O Step q a b)
  rintro d ⟨t,f,hf,rfl⟩
  exact hctx q t f hf a b

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextPseudoDist_zero_iff (q : Q) (a b : U q) :
    contextPseudoDist U Y O Step q a b=0 ↔
      ∀ t f,TypedContext U Step q t f→dist (O t (f a)) (O t (f b))=0 := by
  constructor
  · intro hz t f hf
    exact le_antisymm (hz ▸ context_distance_le U Y O Step q t f hf a b) dist_nonneg
  · intro h
    apply le_antisymm _ (contextPseudoDist_nonneg U Y O Step q a b)
    apply csSup_le (contextDistances_nonempty U Y O Step q a b)
    rintro d ⟨t,f,hf,rfl⟩
    exact (h t f hf).le

-- Independent semantic labels and independently declared target readings.

/- Paper: Proposition 821 "Distinction by contexts" (Appendix G.3). -/
theorem contextGap_partition {L : Type*} (q : Q) (label : U q→ L)
    (target : ∀ t,(U q→U t)→ L→Y t) (e γ : ℝ)
    (herr : ∀ t f,TypedContext U Step q t f→∀ a,
      dist (O t (f a)) (target t f (label a))≤e)
    (hsep : ∀ l l',l≠l'→∃ t f,TypedContext U Step q t f ∧
      γ≤dist (target t f l) (target t f l'))
    (hgap : 4*e<γ) (a b : U q) :
    (label a=label b→contextPseudoDist U Y O Step q a b≤2*e) ∧
    (label a≠label b→γ-2*e≤contextPseudoDist U Y O Step q a b) ∧
    (contextPseudoDist U Y O Step q a b<γ/2 ↔ label a=label b) := by
  have heq : label a=label b→contextPseudoDist U Y O Step q a b≤2*e := by
    intro hab
    apply csSup_le (contextDistances_nonempty U Y O Step q a b)
    rintro d ⟨t,f,hf,rfl⟩
    have ha := herr t f hf a
    have hb := herr t f hf b
    rw [← hab,dist_comm] at hb
    linarith [dist_triangle (O t (f a)) (target t f (label a)) (O t (f b))]
  have hne : label a≠label b→γ-2*e≤contextPseudoDist U Y O Step q a b := by
    intro hab
    obtain ⟨t,f,hf,hs⟩ := hsep _ _ hab
    have ha := herr t f hf a
    have hb := herr t f hf b
    have hd := context_distance_le U Y O Step q t f hf a b
    rw [dist_comm] at ha
    linarith [dist_triangle (target t f (label a)) (O t (f a)) (target t f (label b)),
      dist_triangle (O t (f a)) (O t (f b)) (target t f (label b))]
  refine ⟨heq,hne,?_⟩
  constructor
  · intro hh
    by_contra hab
    linarith [hne hab]
  · intro hab
    linarith [heq hab]

end ContextMetric

section AttentionMass

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/- Paper: Proposition 822 "Composition of normalized messages" (Appendix G.3). -/
theorem attention_merge_relative_masses (a b : ℝ) (u v : F)
    (ha : 0<a) (hb : 0<b) :
    (a+b)⁻¹ • (a • u+b • v)=
      (a/(a+b)) • u+(b/(a+b)) • v := by
  rw [smul_add,smul_smul,smul_smul]
  congr 1 <;> ring

-- Both groups have identical individual normalized summaries in the
-- two experiments. The relative mass of the first group changes.

/- Paper: Proposition 822 "Composition of normalized messages" (Appendix G.3). -/
theorem attention_lost_mass_counterexample :
    (1:ℝ)/(1+1)≠2/(2+1) := by norm_num

end AttentionMass

section FirstOldRead

variable {N : ℕ} {X K A B : Type*}

variable (z z' : ℕ→X) (old old' : ℕ→K)

variable (query : ℕ→X→A) (newKV : ℕ→X→B)

variable {H : Type*} (att : ℕ→A→B→K→H)

variable (post : ℕ→X→H→X)

-- X is the tuple of ALL new-position states; post is pointwise/residual
-- processing after the combined attention. All other independent
-- arguments are fixed identically in the two actual computations.

/- Paper: Proposition 828 "At which step the responses diverge" (Appendix G.3);
   Corollary 829 "First access to old memory" (Appendix G.3). -/
theorem first_old_cache_read (h0 : z 0=z' 0) (hN : z N≠z' N)
    (hz : ∀ j,z (j+1)=post j (z j) (att j (query j (z j)) (newKV j (z j)) (old j)))
    (hz' : ∀ j,z' (j+1)=post j (z' j)
      (att j (query j (z' j)) (newKV j (z' j)) (old' j))) :
    ∃ j<N,(∀ i≤j,z i=z' i) ∧
      query j (z j)=query j (z' j) ∧ newKV j (z j)=newKV j (z' j) ∧
      att j (query j (z j)) (newKV j (z j)) (old j)≠
        att j (query j (z j)) (newKV j (z j)) (old' j) ∧ old j≠old' j := by
  classical
  have hex : ∃ k,z k≠z' k := ⟨N,hN⟩
  let k := Nat.find hex
  have hk : z k≠z' k := Nat.find_spec hex
  have hkN : k≤N := Nat.find_min' hex hN
  have hk0 : k≠0 := by intro h; exact hk (h ▸ h0)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : ∀ i≤j,z i=z' i := by
    intro i hi
    by_contra hh
    exact (Nat.find_min hex (show i<Nat.find hex by omega)) hh
  have hsame := hprev j le_rfl
  have hd : att j (query j (z j)) (newKV j (z j)) (old j)≠
      att j (query j (z j)) (newKV j (z j)) (old' j) := by
    intro he
    apply hk
    rw [hj,hz,hz',← hsame,he]
  refine ⟨j,by omega,hprev,congrArg (query j) hsame,
    congrArg (newKV j) hsame,hd,?_⟩
  intro he
  exact hd (congrArg (att j (query j (z j)) (newKV j (z j))) he)

end FirstOldRead

end

end LTIntRelease.LTInt.P05

