/- Chapter 8, Section 8.2 of the paper: "Correspondence of Observable Responses".
Definition 746, Theorem 747, Corollary 748. -/
import LTIntRelease.Chapter08.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R P04
noncomputable section
universe u v w x y z

/-! ### Definition 746. Excess risk on a diagnostic domain -/

/- Definition 746: `DiagnosticDomain.excessRisk` in `Section02/Definitions.lean`. -/

/-! ### Natural traces and their responses -/

/-! ### Theorem 747. Correspondence of observable responses -/

/-- Theorem 747. Correspondence of observable responses at zero excess risk. -/
theorem observable_correspondence {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    (hD : D.excessRisk = 0) (hchecked : N.CheckedBy D 0) (hsuff : N.Sufficient)
    (E : N.Executions) (hundef : E.CorrectUndefined) :
    -- 1. the unique bijection that matches the signatures
    ∃! φ : ∀ q, N.Covered q ≃ N.ResponseClass q,
      (∀ q (s : N.Covered q), (φ q s).1 = N.external q s.1) ∧
      -- it carries the class of a trace to its actual response
      (∀ q (r : N.Trace q), φ q ⟨N.traceClass q r, r, rfl⟩ = N.responseOf q r) ∧
      -- 2. the projection of the executions onto the response classes is single-valued and
      -- defines a unique operation on the covered domain
      (∀ {q : Q} (f : A.sem.Op q),
        ∃! F : {a // ∃ b, E.Projection N.responseOf f a b} → Option (N.ResponseClass q),
          ∀ a b, E.Projection N.responseOf f a.1 b ↔ F a = b) ∧
      -- the operation corresponds to the semantic one on all covered defined rows
      (E.CoversDefinedRows →
        ∀ {q : Q} (f : A.sem.Op q) (s : ∀ i, N.Covered (A.sem.arg f i)) (s' : A.SemClass q),
          A.quotientOp f (fun i => (s i).1) = some s' →
          ∃ hs' : s' ∈ N.Covered q, ∀ b,
            E.Projection N.responseOf f (fun i => φ _ (s i)) b ↔ b = some (φ q ⟨s', hs'⟩)) ∧
      -- with coverage of all admissible tuples the correspondence is a strong partial
      -- homomorphism: definiteness coincides as well
      (E.CoversDefinedRows → E.CoversAllRows →
        ∀ {q : Q} (f : A.sem.Op q) (s : ∀ i, N.Covered (A.sem.arg f i)),
          ∃! b, E.Projection N.responseOf f (fun i => φ _ (s i)) b ∧
            b.map (fun c => ((φ q).symm c).1) = A.quotientOp f (fun i => (s i).1)) := by
  have hext := observable_correspondence_ext_eq N D hD hchecked
  obtain ⟨φ, hφ⟩ := observable_correspondence_phi_exists hext hsuff
  have hφtr : ∀ q (r : N.Trace q), φ q ⟨N.traceClass q r, r, rfl⟩ = N.responseOf q r :=
    fun q r => Subtype.ext ((hφ q _).trans (hext q r))
  have hsv : ∀ {q : Q} (f : A.sem.Op q) (a : ∀ i, N.ResponseClass (A.sem.arg f i))
      (b b' : Option (N.ResponseClass q)), E.Projection N.responseOf f a b →
      E.Projection N.responseOf f a b' → b = b' :=
    fun f a b b' hb hb' =>
      observable_correspondence_projection_unique hext hsuff E hundef f a b b' hb hb'
  have hlabel : ∀ {q : Q} (f : A.sem.Op q) (s : ∀ i, N.Covered (A.sem.arg f i))
      (r : ∀ i, N.Trace (A.sem.arg f i)), (∀ i, N.traceClass _ (r i) = (s i).1) →
      ∀ i, N.responseOf _ (r i) = φ _ (s i) := fun f s r hr i =>
    Subtype.ext ((hext _ (r i)).symm.trans
      ((congrArg (N.external _) (hr i)).trans (hφ _ (s i)).symm))
  have hsymm : ∀ q (t : N.Trace q), ((φ q).symm (N.responseOf q t)).1 = N.traceClass q t := by
    intro q t
    have h : (φ q).symm (N.responseOf q t) = ⟨N.traceClass q t, t, rfl⟩ :=
      (Equiv.symm_apply_eq _).2 (hφtr q t).symm
    rw [h]
  refine ⟨φ, ⟨hφ, hφtr, ?_, ?_, ?_⟩, ?_⟩
  · intro q f
    exact observable_correspondence_unique_fun (fun a b => E.Projection N.responseOf f a b)
      (fun a b b' hb hb' => hsv f a b b' hb hb')
  · intro hcov q f s s' hs
    obtain ⟨r, t, hrun, hr, ht⟩ := hcov f s s' hs
    have hs' : s' ∈ N.Covered q := ⟨t, ht⟩
    have hresp : N.responseOf q t = φ q ⟨s', hs'⟩ :=
      Subtype.ext ((hext q t).symm.trans ((congrArg (N.external q) ht).trans
        (hφ q ⟨s', hs'⟩).symm))
    have hproj : E.Projection N.responseOf f (fun i => φ _ (s i)) (some (N.responseOf q t)) :=
      ⟨r, some t, hrun, hlabel f s r hr, rfl⟩
    refine ⟨hs', fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
    · rw [hsv f _ b _ hb hproj, hresp]
    · rw [hb, ← hresp]
      exact hproj
  · intro hcov hall q f s
    obtain ⟨r, o, hrun, hr⟩ := hall f s
    have hq := observable_correspondence_run_class E hundef f r o hrun
    have hq' : A.quotientOp f (fun i => (s i).1) = o.map (N.traceClass q) :=
      (congrArg (A.quotientOp f) (funext hr)).symm.trans hq
    have hproj : E.Projection N.responseOf f (fun i => φ _ (s i)) (o.map (N.responseOf q)) :=
      ⟨r, o, hrun, hlabel f s r hr, rfl⟩
    refine ⟨_, ⟨hproj, ?_⟩, fun b hb => hsv f _ _ _ hb.1 hproj⟩
    rw [hq']
    cases o with
    | none => rfl
    | some t => exact congrArg some (hsymm q t)
  · intro ψ hψ
    exact funext fun q => Equiv.ext fun s => Subtype.ext ((hψ.1 q s).trans (hφ q s).symm)

/-! ### Corollary 748. Distinguishability at nonzero risk -/

/-- Corollary 748. Distinguishability of the classes at nonzero excess risk. -/
theorem distinguishability_at_nonzero_risk {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    (μmin γ : ℝ) (hμ : 0 < μmin) (hγ : 0 < γ)
    (hgap : ∀ q, ∀ s ∈ N.Covered q, ∀ s' ∈ N.Covered q, s ≠ s' →
      γ ≤ signatureDistance (N.external q s) (N.external q s'))
    (hchecked : N.CheckedBy D μmin) (E : N.Executions) (hundef : E.CorrectUndefined) :
    -- 1. deviation of the law of the predictor
    (∀ q (r : N.Trace q),
      signatureDistance (N.external q (N.traceClass q r)) (N.response q r) ≤
        Real.sqrt (D.excessRisk / (2 * μmin))) ∧
    (D.excessRisk < μmin * γ ^ 2 / 2 →
      -- 2. the nearest class is unique and equal to the target one
      (∀ q (r : N.Trace q), ∀ s ∈ N.Covered q, s ≠ N.traceClass q r →
        signatureDistance (N.external q (N.traceClass q r)) (N.response q r) <
          signatureDistance (N.external q s) (N.response q r)) ∧
      -- 3. for the identification of a trace with its nearest class, the projection of the
      -- executions is the semantic operation, including the definiteness
      (∀ near : ∀ q, N.Trace q → A.SemClass q,
        (∀ q r, near q r ∈ N.Covered q ∧ ∀ s ∈ N.Covered q,
          signatureDistance (N.external q (near q r)) (N.response q r) ≤
            signatureDistance (N.external q s) (N.response q r)) →
        ∀ {q : Q} (f : A.sem.Op q),
          (∀ r o, E.Run f r o →
            A.quotientOp f (fun i => near _ (r i)) = o.map (near q)) ∧
          (E.CoversDefinedRows → ∀ (s : ∀ i, N.Covered (A.sem.arg f i)) (s' : A.SemClass q),
            A.quotientOp f (fun i => (s i).1) = some s' →
              ∃ r t, E.Run f r (some t) ∧ (∀ i, near _ (r i) = (s i).1) ∧ near q t = s'))) := by
  refine ⟨fun q r => distinguishability_item1 N D hμ hchecked q r, fun hrisk => ⟨?_, ?_⟩⟩
  · intro q r s hs hne
    exact distinguishability_item2 N D hμ hγ hgap hchecked hrisk q r s hs hne
  · intro near hn q f
    have hne := distinguishability_near_eq N D hμ hγ hgap hchecked hrisk near hn
    subst hne
    exact ⟨fun r o h => distinguishability_run_class E hundef f r o h,
      fun hcov s s' hs => hcov f s s' hs⟩

end
end LTIntRelease.LTInt.Ch8
