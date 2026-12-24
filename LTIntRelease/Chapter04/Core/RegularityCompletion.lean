/- Operational factorization and semantic capacity.
In the paper: Sections 3.5, 4.2, 4.3, 4.5, 5.3.
Related paper statements: Theorem 278, Theorem 283, Definition 287, Theorem 288, Proposition 289,
  Remark 290, Theorem 291, Theorem 343, Theorem 347, Theorem 401, Proposition 472. -/
import LTIntRelease.Chapter04.Core.Supplement
import LTIntRelease.Chapter04.Core.Velocity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module Topology

/- Paper: Theorem 278 "Complete topological invariant of a prefix computation" (Section 3.5);
   Proposition 289 "Joint continuous lift" (Section 3.5). -/
/-- The quotient homeomorphism is unique on the full target, by surjectivity. -/
theorem quotient_homeomorph_unique {O X Y : Type*}
    [TopologicalSpace O] [TopologicalSpace X] [TopologicalSpace Y]
    (p : O → X) (q : O → Y) (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (h : SameFibers p q) :
    ∃! e : X ≃ₜ Y, ∀ a,e (p a)=q a := by
  obtain ⟨e,he⟩ := (quotient_homeomorph_iff p q hp hq).1 h
  refine ⟨e,he,?_⟩
  intro f hf
  ext x
  obtain ⟨a,rfl⟩ := hp.surjective x
  rw [hf,he]

/- Paper: Theorem 278 "Complete topological invariant of a prefix computation" (Section 3.5). -/
/-- The whole full-domain prefix diagram, not just its individual traces.
    Adjacent arrows commute on their complete domains. -/
theorem prefix_full_diagram_complete {O : Type*} [TopologicalSpace O]
    {X Y : ℕ → Type*} [∀ i,TopologicalSpace (X i)] [∀ i,TopologicalSpace (Y i)]
    (p : ∀ i,O → X i) (q : ∀ i,O → Y i)
    (f : ∀ i,X i → X (i+1)) (g : ∀ i,Y i → Y (i+1))
    (hp : ∀ i,IsQuotientMap (p i)) (hq : ∀ i,IsQuotientMap (q i))
    (hf : ∀ i a,p (i+1) a=f i (p i a))
    (hg : ∀ i a,q (i+1) a=g i (q i a)) (N : ℕ) :
    (∀ i≤N,SameFibers (p i) (q i)) ↔
    ∃ e : ∀ i,i≤N → X i ≃ₜ Y i,
      (∀ i hi a,e i hi (p i a)=q i a) ∧
      ∀ i (hi : i+1≤N) x,e (i+1) hi (f i x)=g i (e i (by omega) x) := by
  classical
  constructor
  · intro h
    have hE : ∀ i (hi : i≤N),∃ e : X i ≃ₜ Y i,∀ a,e (p i a)=q i a :=
      fun i hi => (quotient_homeomorph_iff (p i) (q i) (hp i) (hq i)).1 (h i hi)
    choose e he using hE
    refine ⟨e,he,?_⟩
    intro i hi x
    obtain ⟨a,rfl⟩ := (hp i).surjective x
    rw [he,← hf,he,hg]
  · rintro ⟨e,he,_⟩ i hi
    exact (quotient_homeomorph_iff (p i) (q i) (hp i) (hq i)).2 ⟨e i hi,he i hi⟩

-- The regularity class is described by its scalar functions; the coordinate
-- condition and closure under composition are proved for C^r in the analytic
-- part of the paper. This is not a claim about arbitrary rings of functions.
def regularPullback {O J : Type*}
    (Good : ((J → ℝ) → ℝ) → Prop) (p : O → J → ℝ) : Set (O → ℝ) :=
  {h | ∃ f,Good f ∧ h=f ∘ p}

/- Paper: Theorem 283 "Functional criterion of regularity" (Section 3.5). -/
/-- Equality of pullback classes iff a reversible map with both coordinate
    families in the declared regularity class transports the full domains. -/
theorem regular_mutual_factor_complete {O J : Type*}
    (Good : ((J → ℝ) → ℝ) → Prop)
    (hcoord : ∀ j,Good (fun x : J → ℝ => x j))
    (hcomp : ∀ (f : (J → ℝ) → ℝ) (C : (J → ℝ) → J → ℝ),
      Good f → (∀ j,Good (fun x => C x j)) → Good (f ∘ C))
    (p q : O → J → ℝ) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    regularPullback Good p=regularPullback Good q ↔
    ∃ e : (J → ℝ) ≃ (J → ℝ),
      (∀ j,Good (fun x => e x j)) ∧ (∀ j,Good (fun x => e.symm x j)) ∧
      ∀ a,e (p a)=q a := by
  classical
  constructor
  · intro h
    have hC (j : J) : ∃ f : (J → ℝ) → ℝ,Good f ∧ ∀ a,f (p a)=q a j := by
      have hm : (fun a => q a j) ∈ regularPullback Good q :=
        ⟨fun x => x j,hcoord j,rfl⟩
      rw [← h] at hm
      obtain ⟨f,hf,he⟩ := hm
      exact ⟨f,hf,fun a => (congrFun he a).symm⟩
    have hD (j : J) : ∃ f : (J → ℝ) → ℝ,Good f ∧ ∀ a,f (q a)=p a j := by
      have hm : (fun a => p a j) ∈ regularPullback Good p :=
        ⟨fun x => x j,hcoord j,rfl⟩
      rw [h] at hm
      obtain ⟨f,hf,he⟩ := hm
      exact ⟨f,hf,fun a => (congrFun he a).symm⟩
    choose c hc hc' using hC
    choose d hd hd' using hD
    let C (x : J → ℝ) (j : J) := c j x
    let D (x : J → ℝ) (j : J) := d j x
    have hCp (a : O) : C (p a)=q a := funext fun j => hc' j a
    have hDq (a : O) : D (q a)=p a := funext fun j => hd' j a
    have hi := mutual_factor_inverse p q C D hp hq hCp hDq
    let e : (J → ℝ) ≃ (J → ℝ) := ⟨C,D,hi.1,hi.2⟩
    exact ⟨e,hc,hd,hCp⟩
  · rintro ⟨e,he,hei,hp'⟩
    apply le_antisymm
    · rintro h ⟨f,hf,rfl⟩
      refine ⟨f ∘ e.symm,hcomp f e.symm hf hei,?_⟩
      funext a
      change f (p a)=f (e.symm (q a))
      rw [← hp' a,e.symm_apply_apply]
    · rintro h ⟨f,hf,rfl⟩
      refine ⟨f ∘ e,hcomp f e hf he,?_⟩
      funext a
      change f (q a)=f (e (p a))
      rw [hp']

/- Paper: Definition 287 "Ideal of equality of states" (Section 3.5);
   Theorem 288 "Double filtration of smooth invariants" (Section 3.5). -/
/-- The algebraic part of the two ideal filtrations, after the analytic
    coordinate factorization has been supplied by Hadamard's lemma.
    No assumption of equality of the ideals is made. -/
theorem fiberIdeal_filtration {R : Type*} [CommRing R]
    {J : ℕ → ℕ → Type*} (g : ∀ l i,J l i → R)
    (hdepth : ∀ l i k,g (l+1) i k ∈ Ideal.span (Set.range (g l i)))
    (hwidth : ∀ l i k,g l i k ∈ Ideal.span (Set.range (g l (i+1)))) :
    (∀ l i,Ideal.span (Set.range (g (l+1) i)) ≤ Ideal.span (Set.range (g l i))) ∧
    (∀ l i,Ideal.span (Set.range (g l i)) ≤ Ideal.span (Set.range (g l (i+1)))) := by
  constructor
  · intro l i
    apply Ideal.span_le.2
    rintro _ ⟨k,rfl⟩
    exact hdepth l i k
  · intro l i
    apply Ideal.span_le.2
    rintro _ ⟨k,rfl⟩
    exact hwidth l i k

private theorem full_fiber_equiv {O X Y : Type*}
    (p : O → X) (q : O → Y)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : SameFibers p q) :
    ∃ e : X ≃ Y,∀ a,e (p a)=q a := by
  classical
  let pick (x : X) : O := Classical.choose (hp x)
  have hpick (x : X) : p (pick x)=x := Classical.choose_spec (hp x)
  let C (x : X) := q (pick x)
  have hC (a : O) : C (p a)=q a := (h _ _).1 (hpick _)
  have hinj : Function.Injective C := by
    intro x y he
    exact (hpick x).symm.trans (((h _ _).2 he).trans (hpick y))
  have hsurj : Function.Surjective C := by
    intro y
    obtain ⟨a,rfl⟩ := hq y
    exact ⟨p a,hC a⟩
  exact ⟨Equiv.ofBijective C ⟨hinj,hsurj⟩,hC⟩

/- Paper: Proposition 289 "Joint continuous lift" (Section 3.5);
   Theorem 291 "Condition of actual integration" (Section 3.5). -/
/-- A compatible family of lifts with the cocycle identity. The relation
    Step need not be globally transitive: the identity holds whenever the
    three pairs are admissible. This covers local flow intervals as well as
    parameter group actions. -/
theorem parameter_lift_cocycle {Θ O X : Type*}
    (P : Θ → O → X) (hP : ∀ θ,Function.Surjective (P θ))
    (Step : Θ → Θ → Prop)
    (hf : ∀ θ η,Step θ η → SameFibers (P θ) (P η)) :
    ∃ C : ∀ θ η,Step θ η → X ≃ X,
      (∀ θ η h a,C θ η h (P θ a)=P η a) ∧
      (∀ θ η κ (h₁ : Step θ η) (h₂ : Step η κ) (h₃ : Step θ κ),
        C θ κ h₃=(C θ η h₁).trans (C η κ h₂)) ∧
      (∀ θ (h : Step θ θ),C θ θ h=Equiv.refl X) := by
  classical
  have he (θ η : Θ) (h : Step θ η) : ∃ e : X ≃ X,∀ a,e (P θ a)=P η a :=
    full_fiber_equiv (P θ) (P η) (hP θ) (hP η) (hf θ η h)
  choose C hc using he
  refine ⟨C,hc,?_,?_⟩
  · intro θ η κ h₁ h₂ h₃
    ext x
    obtain ⟨a,rfl⟩ := hP θ x
    change C θ κ h₃ (P θ a)=C η κ h₂ (C θ η h₁ (P θ a))
    rw [hc,hc,hc]
  · intro θ h
    ext x
    obtain ⟨a,rfl⟩ := hP θ x
    exact hc θ θ h a

/- Paper: Proposition 289 "Joint continuous lift" (Section 3.5). -/
/-- The actual joint quotient property implies joint continuity of the lift.
    The paper establishes this quotient property analytically via locally uniform
    properness. It is not inferred from continuity of separate fibers. -/
theorem parameter_lift_continuous {A Θ O X : Type*}
    [TopologicalSpace A] [TopologicalSpace Θ] [TopologicalSpace O] [TopologicalSpace X]
    (P : Θ → O → X) (T : A → Θ → Θ)
    (C : A → Θ → X → X)
    (hQ : IsQuotientMap (fun z : A × Θ × O => (z.1,z.2.1,P z.2.1 z.2.2)))
    (hC : ∀ a θ x,C a θ (P θ x)=P (T a θ) x)
    (hcont : Continuous (fun z : A × Θ × O => P (T z.1 z.2.1) z.2.2)) :
    Continuous (fun z : A × Θ × X => C z.1 z.2.1 z.2.2) := by
  apply hQ.continuous_iff.2
  change Continuous (fun z : A × Θ × O => C z.1 z.2.1 (P z.2.1 z.2.2))
  have he : (fun z : A × Θ × O => C z.1 z.2.1 (P z.2.1 z.2.2)) =
      fun z : A × Θ × O => P (T z.1 z.2.1) z.2.2 :=
    funext fun z => hC z.1 z.2.1 z.2.2
  rw [he]
  exact hcont

/- Paper: Remark 290 "Finiteness of the tangent constraints" (Section 3.5);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Theorem 401 "Functional sensitivity and transport of forms" (Section 4.5);
   Proposition 472 "Decomposition of the Fisher information" (Section 5.3). -/
/-- Equal spans of actual linear covectors give exactly the same set of
    velocities. In finite dimensions a subset of at most dim H* suffices. -/
theorem constraint_kernel_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (S T : Set (H →ₗ[ℝ] ℝ))
    (h : Submodule.span ℝ S=Submodule.span ℝ T) :
    ∀ v : H,(∀ f∈S,f v=0) ↔ (∀ f∈T,f v=0) := by
  intro v
  let e : (H →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f v
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  have he (U : Set (H →ₗ[ℝ] ℝ)) :
      (∀ f∈U,f v=0) ↔ Submodule.span ℝ U≤LinearMap.ker e := by
    constructor
    · intro hU
      apply Submodule.span_le.2
      intro f hf
      exact hU f hf
    · intro hU f hf
      exact hU (Submodule.subset_span hf)
  rw [he S,he T,h]

/- Paper: Remark 290 "Finiteness of the tangent constraints" (Section 3.5);
   Proposition 472 "Decomposition of the Fisher information" (Section 5.3). -/
theorem finite_independent_constraints {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ (H →ₗ[ℝ] ℝ)] (S : Set (H →ₗ[ℝ] ℝ)) :
    ∃ T : Finset (H →ₗ[ℝ] ℝ), (↑T : Set (H →ₗ[ℝ] ℝ))⊆S ∧
      T.card≤finrank ℝ (H →ₗ[ℝ] ℝ) ∧
      ∀ v : H,(∀ f∈S,f v=0) ↔ (∀ f∈(↑T : Set (H →ₗ[ℝ] ℝ)),f v=0) := by
  classical
  obtain ⟨T,hT,hcard,hspan,_⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  refine ⟨T,hT,?_,constraint_kernel_eq S (↑T : Set (H →ₗ[ℝ] ℝ)) hspan.symm⟩
  rw [hcard]
  exact Submodule.finrank_le _

/- Paper: Theorem 278 "Complete topological invariant of a prefix computation" (Section 3.5);
   Theorem 291 "Condition of actual integration" (Section 3.5);
   Theorem 347 "Composition and loss of distinctions" (Section 4.3). -/
/-- The finite-time consequence of the actual two-sided fiber conservation.
    The analytic ODE proof of that conservation is separate; it is not
    replaced by a claimed formal ODE existence theorem.
    Every interface is a full surjective prefix. -/
theorem flow_fiber_diagram_complete {O : Type*} {X : ℕ → Type*}
    (P Q : ∀ i,O → X i)
    (F G : ∀ i,X i → X (i+1)) (N : ℕ)
    (hP : ∀ i≤N,Function.Surjective (P i))
    (hQ : ∀ i≤N,Function.Surjective (Q i))
    (hF : ∀ i a,P (i+1) a=F i (P i a))
    (hG : ∀ i a,Q (i+1) a=G i (Q i a))
    (hfibers : ∀ i≤N,SameFibers (P i) (Q i))
    (hTerm : P N=Q N) :
    ∃ C : ∀ i,i≤N → X i ≃ X i,
      (∀ i hi a,C i hi (P i a)=Q i a) ∧
      (∀ i (hi : i+1≤N) x,C (i+1) hi (F i x)=G i (C i (by omega) x)) ∧
      C N le_rfl=Equiv.refl (X N) := by
  classical
  have he (i : ℕ) (hi : i≤N) : ∃ e : X i ≃ X i,∀ a,e (P i a)=Q i a :=
    full_fiber_equiv (P i) (Q i) (hP i hi) (hQ i hi) (hfibers i hi)
  choose C hc using he
  refine ⟨C,hc,?_,?_⟩
  · intro i hi x
    obtain ⟨a,rfl⟩ := hP i (by omega) x
    rw [hc,← hF,hc,hG]
  · ext x
    obtain ⟨a,rfl⟩ := hP N le_rfl x
    rw [hc,← hTerm] <;> rfl

end
end LTIntRelease.LTInt.P03
