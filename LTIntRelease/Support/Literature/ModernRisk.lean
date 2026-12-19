/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernStochasticTree

namespace LTIntRelease.Literature.ModernCausal.Risk
open scoped BigOperators
open Classical Stochastic
noncomputable section

-- A class of actual logit functions; membership must be proved by an
-- architecture-specific witness/bridge. No arbitrary functions are included
-- just because they realize the desired target.
abbrev LogitClass (A B : Type*) := Set (List A→B→ℝ)
def probability {A B : Type*} [Fintype B] (z : List A→B→ℝ) (p : List A) (b : B) : ℝ :=
  softmax (z p) b
def HasMargin {A B : Type*} (C : LogitClass A B) (D : Set (List A))
    (f : List A→B) : Prop :=
  ∃ z∈C,∃ γ : ℝ,0<γ ∧ ∀ p∈D,Margin (z p) (f p) γ
def HasConfidence {A B : Type*} [Fintype B] (C : LogitClass A B) (D : Set (List A))
    (f : List A→B) : Prop :=
  ∃ z∈C,∃ ρ : ℝ,1/2<ρ ∧ ∀ p∈D,ρ≤probability z p (f p)
def UniformApprox {A B : Type*} [Fintype B] (C : LogitClass A B) (D : Set (List A))
    (f : List A→B) : Prop :=
  ∀ ε : ℝ,0<ε→∃ z∈C,∀ p∈D,1-ε<probability z p (f p)
def ScaleClosed {A B : Type*} (C : LogitClass A B) : Prop :=
  ∀ z∈C,∀ β : ℝ,0<β→(fun p b=>β*z p b)∈C

theorem softmax_le_one {B : Type*} [Fintype B] [Nonempty B] (z : B→ℝ) (a : B) :
    softmax z a≤1 := by
  have h := softmax_normalized z
  rw [←h.2]
  exact Finset.single_le_sum (fun b _=>h.1 b) (Finset.mem_univ a)

theorem probability_gap {B : Type*} [Fintype B] [Nonempty B] (z : B→ℝ)
    (a b : B) (hab:b≠a) (ρ : ℝ) (hρ:0<ρ) (h:ρ≤softmax z a) :
    2-1/ρ≤z a-z b := by
  let Z := ∑ c,Real.exp (z c)
  have hZ:0<Z := softmax_den_pos z
  have h1 : ρ*Z≤Real.exp (z a) := (le_div_iff₀ hZ).mp h
  have h2 : Real.exp (z a)+Real.exp (z b)≤Z := by
    let S : Finset B := {a,b}
    have hsub : S⊆Finset.univ := Finset.subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun c _ _=>(Real.exp_pos (z c)).le)
    simpa [S,Ne.symm hab,add_comm] using hh
  have he := Real.add_one_le_exp (z b-z a)
  have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos (z a)).le
  have hex : Real.exp (z b-z a)*Real.exp (z a)=Real.exp (z b) := by
    rw [←Real.exp_add,sub_add_cancel]
  rw [hex] at hmul
  have h3 : ρ*(Real.exp (z a)+Real.exp (z b))≤Real.exp (z a) :=
    (mul_le_mul_of_nonneg_left h2 hρ.le).trans h1
  have h4 : ρ*(2+z b-z a)*Real.exp (z a)≤Real.exp (z a) := by
    have hh := mul_le_mul_of_nonneg_left hmul hρ.le
    nlinarith only [hh,h3]
  have h5 : ρ*(2+z b-z a)≤1 := (mul_le_iff_le_one_left (Real.exp_pos (z a))).mp h4
  have h6 : 2+z b-z a≤1/ρ := (le_div_iff₀ hρ).2 (by nlinarith)
  linarith

theorem confidence_implies_margin {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (h:HasConfidence C D f) : HasMargin C D f := by
  obtain ⟨z,hz,ρ,hρ,hp⟩ := h
  have hr : 0<ρ := by linarith
  have hg : 0<2-1/ρ := by
    have h1 : 1/ρ<2 := (div_lt_iff₀ hr).2 (by linarith)
    linarith
  refine ⟨z,hz,2-1/ρ,hg,?_⟩
  intro p hpD b hb
  exact probability_gap (z p) (f p) b hb ρ hr (hp p hpD)

theorem softmax_error_bound {B : Type*} [Fintype B] [Nonempty B]
    (z : B→ℝ) (a : B) (g : ℝ) (h:Margin z a g) :
    1-softmax z a≤(Fintype.card B:ℝ)*Real.exp (-g) := by
  let S := (Finset.univ : Finset B).erase a
  let Z := ∑ b,Real.exp (z b)
  have hZ:0<Z := softmax_den_pos z
  have ha : Real.exp (z a)≤Z :=
    Finset.single_le_sum (fun b _=>(Real.exp_pos _).le) (Finset.mem_univ a)
  have hsum : ∑ b∈S,Real.exp (z b)≤(Fintype.card B:ℝ)*Real.exp (z a-g) := by
    calc
      _ ≤ ∑ _∈S,Real.exp (z a-g) := by
        apply Finset.sum_le_sum
        intro b hb
        exact Real.exp_le_exp.mpr (by linarith [h b (Finset.mem_erase.mp hb).1])
      _ = (S.card:ℝ)*Real.exp (z a-g) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact_mod_cast (Finset.card_le_card (Finset.subset_univ S))
  have hs : (∑ b∈S,Real.exp (z b))+Real.exp (z a)=Z :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  change 1-Real.exp (z a)/Z≤_
  have he : 1-Real.exp (z a)/Z=(∑ b∈S,Real.exp (z b))/Z := by
    field_simp [ne_of_gt hZ]
    linarith
  rw [he]
  -- Normalize the bound using the target term in the denominator.
  apply (div_le_iff₀ hZ).2
  have hExp : Real.exp (z a-g)=Real.exp (z a)*Real.exp (-g) := by
    rw [←Real.exp_add]; congr 1
  rw [hExp] at hsum
  exact hsum.trans (by
    have hm := mul_le_mul_of_nonneg_left ha
      (show 0≤(Fintype.card B:ℝ)*Real.exp (-g) by positivity)
    nlinarith only [hm])

theorem margin_implies_approx {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (hscale:ScaleClosed C) (h:HasMargin C D f) : UniformApprox C D f := by
  obtain ⟨z,hz,γ,hγ,hM⟩ := h
  intro ε hε
  let K : ℝ := Fintype.card B
  let β := (K/ε+1)/γ
  have hK:0≤K := by dsimp [K]; positivity
  have hβ:0<β := by dsimp [β]; positivity
  have hβγ : β*γ=K/ε+1 := by unfold β; field_simp [ne_of_gt hγ]; ring
  refine ⟨fun p b=>β*z p b,hscale z hz β hβ,?_⟩
  intro p hp
  have hgap : Margin (fun b=>β*z p b) (f p) (β*γ) := by
    intro b hb
    have h := mul_le_mul_of_nonneg_left (hM p hp b hb) hβ.le
    show β*γ≤β*z p (f p)-β*z p b
    nlinarith only [h]
  have herr := softmax_error_bound _ _ _ hgap
  have hex : Real.exp (-β*γ)*Real.exp (β*γ)=1 := by
    rw [←Real.exp_add]; simp
  have h1 : K<ε*Real.exp (β*γ) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β*γ)) hε.le
    have h3 : ε*(K/ε+1)=K+ε := by field_simp [ne_of_gt hε] <;> ring
    have h4 : ε*(β*γ+1)=K+2*ε := by rw [hβγ]; linarith [h3]
    linarith [h2,h4,hε]
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-β*γ))
  rw [show Real.exp (-β*γ)* (ε*Real.exp (β*γ))=ε from by
    rw [mul_left_comm,hex,mul_one]] at h2
  have h3 : K*Real.exp (-(β*γ))<ε := by simpa [neg_mul,mul_comm] using h2
  change 1-ε<softmax (fun b=>β*z p b) (f p)
  dsimp [K] at h3
  linarith

theorem approx_implies_confidence {A B : Type*} [Fintype B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (h:UniformApprox C D f) : HasConfidence C D f := by
  obtain ⟨z,hz,hz'⟩ := h (1/4) (by norm_num)
  refine ⟨z,hz,3/4,by norm_num,?_⟩
  intro p hp
  linarith [hz' p hp]

theorem margin_approx_iff {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (hscale:ScaleClosed C) : HasMargin C D f↔UniformApprox C D f :=
  ⟨margin_implies_approx C D f hscale,
    fun h=>confidence_implies_margin C D f (approx_implies_confidence C D f h)⟩

theorem margin_confidence_iff {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (hscale:ScaleClosed C) : HasMargin C D f↔HasConfidence C D f :=
  ⟨fun h=>approx_implies_confidence C D f (margin_implies_approx C D f hscale h),
    confidence_implies_margin C D f⟩

def errors {A B : Type*} [Fintype B] (z : List A→B→ℝ)
    (D : Set (List A)) (f : List A→B) : Set ℝ :=
  (fun p=>1-probability z p (f p)) '' D
def worstError {A B : Type*} [Fintype B] (z : List A→B→ℝ)
    (D : Set (List A)) (f : List A→B) : ℝ := sSup (errors z D f)
def riskSet {A B : Type*} [Fintype B] (C : LogitClass A B)
    (D : Set (List A)) (f : List A→B) : Set ℝ :=
  (fun z=>worstError z D f) '' C
def structuralRisk {A B : Type*} [Fintype B] (C : LogitClass A B)
    (D : Set (List A)) (f : List A→B) : ℝ := sInf (riskSet C D f)

theorem error_bounds {A B : Type*} [Fintype B] [Nonempty B]
    (z : List A→B→ℝ) (p : List A) (f : List A→B) :
    0≤1-probability z p (f p) ∧ 1-probability z p (f p)≤1 := by
  unfold probability
  constructor
  · linarith [softmax_le_one (z p) (f p)]
  · linarith [softmax_pos (z p) (f p)]
theorem error_le_worst {A B : Type*} [Fintype B] [Nonempty B]
    (z : List A→B→ℝ) (D : Set (List A)) (f : List A→B)
    (p : List A) (hp:p∈D) : 1-probability z p (f p)≤worstError z D f := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact (error_bounds z q f).2
  · exact ⟨p,hp,rfl⟩
theorem worst_le {A B : Type*} [Fintype B] (z : List A→B→ℝ)
    (D : Set (List A)) (f : List A→B) (hD:D.Nonempty) (e : ℝ)
    (h:∀ p∈D,1-probability z p (f p)≤e) : worstError z D f≤e := by
  apply csSup_le
  · obtain ⟨p,hp⟩ := hD
    exact ⟨_,p,hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact h p hp
theorem worst_nonneg {A B : Type*} [Fintype B] [Nonempty B]
    (z : List A→B→ℝ) (D : Set (List A)) (f : List A→B) (hD:D.Nonempty) :
    0≤worstError z D f := by
  obtain ⟨p,hp⟩ := hD
  exact (error_bounds z p f).1.trans (error_le_worst z D f p hp)
theorem risk_nonempty {A B : Type*} [Fintype B] (C : LogitClass A B)
    (D : Set (List A)) (f : List A→B) (hC:C.Nonempty) :
    (riskSet C D f).Nonempty := by
  obtain ⟨z,hz⟩ := hC
  exact ⟨_,z,hz,rfl⟩
theorem risk_bddBelow {A B : Type*} [Fintype B] [Nonempty B] (C : LogitClass A B)
    (D : Set (List A)) (f : List A→B) (hD:D.Nonempty) :
    BddBelow (riskSet C D f) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact worst_nonneg z D f hD
theorem risk_nonneg {A B : Type*} [Fintype B] [Nonempty B] (C : LogitClass A B)
    (D : Set (List A)) (f : List A→B) (hC:C.Nonempty) (hD:D.Nonempty) :
    0≤structuralRisk C D f := by
  apply le_csInf (risk_nonempty C D f hC)
  rintro _ ⟨z,hz,rfl⟩
  exact worst_nonneg z D f hD
theorem risk_le_worst {A B : Type*} [Fintype B] [Nonempty B] (C : LogitClass A B)
    (D : Set (List A)) (f : List A→B) (z : List A→B→ℝ) (hz:z∈C) (hD:D.Nonempty) :
    structuralRisk C D f≤worstError z D f :=
  csInf_le (risk_bddBelow C D f hD) ⟨z,hz,rfl⟩

theorem risk_lower_no_confidence {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (hC:C.Nonempty) (hn:¬HasConfidence C D f) : 1/2≤structuralRisk C D f := by
  apply le_csInf (risk_nonempty C D f hC)
  rintro _ ⟨z,hz,rfl⟩
  by_contra h
  have hl : worstError z D f<1/2 := lt_of_not_ge h
  apply hn
  refine ⟨z,hz,1-worstError z D f,by linarith,?_⟩
  intro p hp
  linarith [error_le_worst z D f p hp]

theorem risk_zero_approx {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (hC:C.Nonempty) (hD:D.Nonempty) (h:UniformApprox C D f) :
    structuralRisk C D f=0 := by
  apply le_antisymm _ (risk_nonneg C D f hC hD)
  by_contra hn
  have hp : 0<structuralRisk C D f := lt_of_not_ge hn
  obtain ⟨z,hz,hε⟩ := h (structuralRisk C D f/2) (by linarith)
  have h1 := risk_le_worst C D f z hz hD
  have h2 := worst_le z D f hD (structuralRisk C D f/2)
    (fun p hp=>by linarith [hε p hp])
  linarith

theorem structural_gap_dichotomy {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (hC:C.Nonempty) (hD:D.Nonempty) (hscale:ScaleClosed C) :
    (HasMargin C D f→structuralRisk C D f=0) ∧
    (¬HasMargin C D f→1/2≤structuralRisk C D f) := by
  constructor
  · intro h
    exact risk_zero_approx C D f hC hD (margin_implies_approx C D f hscale h)
  · intro h
    apply risk_lower_no_confidence C D f hC
    intro hc
    exact h (confidence_implies_margin C D f hc)

-- The full architectural characterization is derived only after proving
-- both implications using a concrete class C; this theorem is not that bridge.
theorem characterization_of_iff {A B : Type*} [Fintype B] [Nonempty B]
    (C : LogitClass A B) (D : Set (List A)) (f : List A→B)
    (P : Prop) (hscale:ScaleClosed C) (hnec:HasMargin C D f→P)
    (hsuf:P→HasMargin C D f) :
    (HasMargin C D f↔P) ∧
    (HasConfidence C D f↔P) ∧ (UniformApprox C D f↔P) :=
  ⟨⟨hnec,hsuf⟩,(margin_confidence_iff C D f hscale).symm.trans ⟨hnec,hsuf⟩,
    (margin_approx_iff C D f hscale).symm.trans ⟨hnec,hsuf⟩⟩

end
end LTIntRelease.Literature.ModernCausal.Risk
