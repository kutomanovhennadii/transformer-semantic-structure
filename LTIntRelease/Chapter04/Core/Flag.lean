/- Operational factorization and semantic capacity.
In the paper: Sections 3.4, 3.6.
Related paper statements: Proposition 258, Proposition 261, Corollary 295. -/
import LTIntRelease.Chapter04.Core.Core

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup H] [Module ℝ H]

/- Paper: Proposition 261 "Complete invariants of general channel actions" (Section 3.4). -/
theorem equal_range_transport (F G : V →ₗ[ℝ] H)
    (h : LinearMap.range F = LinearMap.range G) :
    ∃ e : V ≃ₗ[ℝ] V, ∀ v, G v = F (e v) := by
  let p := LinearMap.ker F
  let q := LinearMap.ker G
  obtain ⟨p',hp⟩ := p.exists_isCompl
  obtain ⟨q',hq⟩ := q.exists_isCompl
  let eR : LinearMap.range G ≃ₗ[ℝ] LinearMap.range F := LinearEquiv.ofEq _ _ h.symm
  let eQ : (V ⧸ q) ≃ₗ[ℝ] (V ⧸ p) :=
    G.quotKerEquivRange.trans (eR.trans F.quotKerEquivRange.symm)
  have hdim := eQ.finrank_eq
  have hf := p.finrank_quotient_add_finrank
  have hg := q.finrank_quotient_add_finrank
  have hk : finrank ℝ q = finrank ℝ p := by omega
  let eK : q ≃ₗ[ℝ] p := LinearEquiv.ofFinrankEq (↥q) (↥p) hk
  let eC : q' ≃ₗ[ℝ] p' :=
    (Submodule.quotientEquivOfIsCompl q q' hq).symm.trans
      (eQ.trans (Submodule.quotientEquivOfIsCompl p p' hp))
  let dF := Submodule.prodEquivOfIsCompl p p' hp
  let dG := Submodule.prodEquivOfIsCompl q q' hq
  let e : V ≃ₗ[ℝ] V := dG.symm.trans ((eK.prodCongr eC).trans dF)
  refine ⟨e,?_⟩
  intro v
  let t : q × q' := dG.symm v
  have hv : v = (t.1 : V) + (t.2 : V) := by
    calc
      v = dG t := (dG.apply_symm_apply v).symm
      _ = _ := rfl
  have he : e v = (eK t.1 : V) + (eC t.2 : V) := rfl
  have hzG : G (t.1 : V) = 0 := t.1.property
  have hzF : F (eK t.1 : V) = 0 := (eK t.1).property
  have hqF : p.mkQ (eC t.2 : V) = eQ (q.mkQ (t.2 : V)) := by
    change p.mkQ ((Submodule.quotientEquivOfIsCompl p p' hp
      (eQ ((Submodule.quotientEquivOfIsCompl q q' hq).symm t.2))) : V) = _
    simp
  have hquot : (F.quotKerEquivRange (eQ (q.mkQ (t.2 : V))) : H) = G (t.2 : V) := by
    change (F.quotKerEquivRange (F.quotKerEquivRange.symm
      (eR (G.quotKerEquivRange (q.mkQ (t.2 : V))))) : H) = G (t.2 : V)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hrest : F (eC t.2 : V) = G (t.2 : V) := by
    calc
      F (eC t.2 : V) = (F.quotKerEquivRange (p.mkQ (eC t.2 : V)) : H) := rfl
      _ = _ := by rw [hqF,hquot]
  calc
    G v = G (t.2 : V) := by conv_lhs => rw [hv]; rw [map_add,hzG,zero_add]
    _ = F (eC t.2 : V) := hrest.symm
    _ = F (e v) := by rw [he,map_add,hzF,zero_add]

theorem sub_mem_iff_quot_eq (D : Submodule ℝ H) (x y : H) :
    x-y ∈ D ↔ D.mkQ x = D.mkQ y := by
  calc
    x-y ∈ D ↔ x-y ∈ LinearMap.ker D.mkQ := by rw [Submodule.ker_mkQ]
    _ ↔ D.mkQ x = D.mkQ y := by rw [LinearMap.mem_ker,map_sub,sub_eq_zero]

theorem quotient_range_of_sup_eq (D : Submodule ℝ H) (F G : V →ₗ[ℝ] H)
    (h : D ⊔ LinearMap.range F = D ⊔ LinearMap.range G) :
    LinearMap.range (D.mkQ.comp F) = LinearMap.range (D.mkQ.comp G) := by
  have incl (A B : V →ₗ[ℝ] H)
      (hh : D ⊔ LinearMap.range A = D ⊔ LinearMap.range B) :
      LinearMap.range (D.mkQ.comp A) ≤ LinearMap.range (D.mkQ.comp B) := by
    rintro z ⟨v,rfl⟩
    have hm : A v ∈ D ⊔ LinearMap.range B := by
      rw [← hh]
      exact Submodule.mem_sup_right ⟨v,rfl⟩
    obtain ⟨d,hd,w,hw,he⟩ := Submodule.mem_sup.1 hm
    obtain ⟨u,rfl⟩ := hw
    have hd0 : D.mkQ d = 0 := by
      change d ∈ LinearMap.ker D.mkQ
      simpa only [Submodule.ker_mkQ] using hd
    refine ⟨u,?_⟩
    change D.mkQ (B u) = D.mkQ (A v)
    rw [← he,map_add,hd0,zero_add]
  exact le_antisymm (incl F G h) (incl G F h.symm)

theorem block_step_iff (D : Submodule ℝ H) (F G : V →ₗ[ℝ] H) :
    D ⊔ LinearMap.range F = D ⊔ LinearMap.range G ↔
      ∃ e : V ≃ₗ[ℝ] V, ∀ v, G v - F (e v) ∈ D := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := equal_range_transport (D.mkQ.comp F) (D.mkQ.comp G)
      (quotient_range_of_sup_eq D F G h)
    exact ⟨e,fun v => (sub_mem_iff_quot_eq D _ _).2 (he v)⟩
  · rintro ⟨e,he⟩
    have hm (v : V) : G v ∈ D ⊔ LinearMap.range F := by
      apply Submodule.mem_sup.2
      exact ⟨G v-F (e v),he v,F (e v),⟨e v,rfl⟩,sub_add_cancel _ _⟩
    have hn (v : V) : F v ∈ D ⊔ LinearMap.range G := by
      have hd : G (e.symm v)-F v ∈ D := by simpa using he (e.symm v)
      refine Submodule.mem_sup.2 ⟨-(G (e.symm v)-F v),D.neg_mem hd,
        G (e.symm v),⟨e.symm v,rfl⟩,?_⟩
      abel
    exact le_antisymm
      (sup_le le_sup_left (by rintro z ⟨v,rfl⟩; exact hn v))
      (sup_le le_sup_left (by rintro z ⟨v,rfl⟩; exact hm v))

def flag (D : Submodule ℝ H) (F : ℕ → V →ₗ[ℝ] H) : ℕ → Submodule ℝ H
  | 0 => D
  | n+1 => flag D F n ⊔ LinearMap.range (F n)

/- Paper: Corollary 295 "Limit of a broad bijective comparison" (Section 3.6). -/
theorem flag_iff_steps (D : Submodule ℝ H) (F G : ℕ → V →ₗ[ℝ] H) (n : ℕ) :
    (∀ i ≤ n, flag D F i = flag D G i) ↔
      (∀ i < n, ∃ e : V ≃ₗ[ℝ] V, ∀ v, G i v-F i (e v) ∈ flag D F i) := by
  constructor
  · intro h i hi
    apply (block_step_iff (flag D F i) (F i) (G i)).1
    have hs := h (i+1) (by omega)
    change flag D F i ⊔ LinearMap.range (F i) =
      flag D G i ⊔ LinearMap.range (G i) at hs
    rw [← h i (by omega)] at hs
    exact hs
  · intro h i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hs := (block_step_iff (flag D F i) (F i) (G i)).2 (h i (by omega))
      change flag D F i ⊔ LinearMap.range (F i) =
        flag D G i ⊔ LinearMap.range (G i)
      rw [← hprev]
      exact hs

/- Paper: Proposition 258 "Relative system of prefix quotients" (Section 3.4). -/
theorem relative_flag_transport (U V U' V' D : Submodule ℝ H)
    (hu : U = U') (hv : V = V') :
    (U ⊔ V).map D.mkQ = (U' ⊔ V').map D.mkQ := by rw [hu,hv]

end
end LTIntRelease.LTInt.P03
