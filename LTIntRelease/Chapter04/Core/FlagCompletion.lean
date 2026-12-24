/- Operational factorization and semantic capacity.
In the paper: Sections 3.2, 3.4.
Related paper statements: Definition 244, Theorem 246, Proposition 261, Theorem 266. -/
import LTIntRelease.Chapter04.Core.Flag
import LTIntRelease.Chapter04.Core.JointExtension
import LTIntRelease.Chapter04.Core.FunctionalCompletion
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module

variable {H : Type*} [AddCommGroup H] [Module ℝ H]
variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]

-- Use the existing Flag.block_step_iff for every (possibly differently sized) block.
def dependentFlag (D : Submodule ℝ H) (F : ∀ i, V i →ₗ[ℝ] H) :
    ℕ → Submodule ℝ H
  | 0 => D
  | i+1 => dependentFlag D F i ⊔ LinearMap.range (F i)

/- Paper: Theorem 246 "Completeness of the linear and affine flags" (Section 3.2). -/
theorem dependentFlag_iff_steps (D : Submodule ℝ H)
    (F G : ∀ i, V i →ₗ[ℝ] H) (N : ℕ) :
    (∀ i ≤ N, dependentFlag D F i = dependentFlag D G i) ↔
    (∀ i < N, ∃ e : V i ≃ₗ[ℝ] V i,
      ∀ v, G i v - F i (e v) ∈ dependentFlag D F i) := by
  constructor
  · intro h i hi
    apply (block_step_iff (dependentFlag D F i) (F i) (G i)).1
    have hs := h (i+1) (by omega)
    change dependentFlag D F i ⊔ LinearMap.range (F i) =
      dependentFlag D G i ⊔ LinearMap.range (G i) at hs
    rwa [← h i (by omega)] at hs
  · intro h i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      change dependentFlag D F i ⊔ LinearMap.range (F i) =
        dependentFlag D G i ⊔ LinearMap.range (G i)
      rw [← ih (by omega)]
      exact (block_step_iff _ _ _).2 (h i (by omega))

variable {P : ℕ → Type*} [∀ i, AddCommGroup (P i)]
  [∀ i, Module ℝ (P i)] [∀ i, FiniteDimensional ℝ (P i)]

/-- A prefix coefficient space is built by adjoining a new block.
    This is a coordinate decomposition, not a hypothesis about the wanted transport. -/
def prefixInclusion (d : ∀ i, P (i+1) ≃ₗ[ℝ] P i × V i)
    (i : ℕ) (u : P i) : P (i+1) := (d i).symm (u,0)

private theorem range_step
    (d : P (i+1) ≃ₗ[ℝ] P i × V i)
    (A : P i →ₗ[ℝ] H) (f : V i →ₗ[ℝ] H)
    (B : P (i+1) →ₗ[ℝ] H)
    (h : ∀ u v, B (d.symm (u,v)) = A u + f v) :
    LinearMap.range B = LinearMap.range A ⊔ LinearMap.range f := by
  apply le_antisymm
  · rintro z ⟨p,rfl⟩
    let t := d p
    have ht : p = d.symm (t.1,t.2) := (d.symm_apply_apply p).symm
    rw [ht,h]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨t.1,rfl⟩)
      (Submodule.mem_sup_right ⟨t.2,rfl⟩)
  · intro z hz
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.1 hz
    obtain ⟨p,rfl⟩ := hu
    obtain ⟨q,rfl⟩ := hv
    exact ⟨d.symm (p,q), (h p q).trans he⟩

-- The actual lower block is constructed by lifting the difference through
-- the old range.  Both diagonal blocks are invertible.
private theorem extend_prefix_transport
    (d : P (i+1) ≃ₗ[ℝ] P i × V i)
    (A B : P i →ₗ[ℝ] H) (f g : V i →ₗ[ℝ] H)
    (F G : P (i+1) →ₗ[ℝ] H)
    (hF : ∀ u v, F (d.symm (u,v)) = A u + f v)
    (hG : ∀ u v, G (d.symm (u,v)) = B u + g v)
    (e : P i ≃ₗ[ℝ] P i) (he : ∀ u, B u = A (e u))
    (hR : LinearMap.range F = LinearMap.range G) :
    ∃ e' : P (i+1) ≃ₗ[ℝ] P (i+1),
      (∀ x, G x = F (e' x)) ∧
      (∀ u, e' (d.symm (u,0)) = d.symm (e u,0)) := by
  have hAB : LinearMap.range A = LinearMap.range B := by
    apply le_antisymm
    · rintro z ⟨u,rfl⟩
      exact ⟨e.symm u, by rw [he,e.apply_symm_apply]⟩
    · rintro z ⟨u,rfl⟩
      exact ⟨e u,(he u).symm⟩
  have hS : LinearMap.range A ⊔ LinearMap.range f =
      LinearMap.range A ⊔ LinearMap.range g := by
    calc
      LinearMap.range A ⊔ LinearMap.range f = LinearMap.range F :=
        (range_step d A f F hF).symm
      _ = LinearMap.range G := hR
      _ = LinearMap.range B ⊔ LinearMap.range g := range_step d B g G hG
      _ = LinearMap.range A ⊔ LinearMap.range g := by rw [← hAB]
  obtain ⟨vmap,hvmap⟩ := (block_step_iff (LinearMap.range A) f g).1 hS
  obtain ⟨lift,hlift⟩ := reader_range_lift A
  let delta := g - f.comp vmap.toLinearMap
  let corr := lift.comp (delta.codRestrict (LinearMap.range A) hvmap)
  have hc (v : V i) : A (corr v) = g v - f (vmap v) :=
    hlift ⟨delta v,hvmap v⟩
  let k : (P i × V i) ≃ₗ[ℝ] (P i × V i) :=
    { toFun := fun x => (e x.1 + corr x.2, vmap x.2)
      invFun := fun y => (e.symm (y.1 - corr (vmap.symm y.2)), vmap.symm y.2)
      left_inv := by intro x; apply Prod.ext <;> simp
      right_inv := by intro x; apply Prod.ext <;> simp
      map_add' := by
        intro x y
        apply Prod.ext
        · change e (x.1+y.1) + corr (x.2+y.2) =
            (e x.1+corr x.2)+(e y.1+corr y.2)
          rw [map_add,map_add]; abel
        · exact map_add vmap x.2 y.2
      map_smul' := by
        intro c x
        apply Prod.ext
        · change e (c • x.1)+corr (c • x.2) = c • (e x.1+corr x.2)
          rw [map_smul,map_smul,smul_add]
        · exact map_smul vmap c x.2 }
  let e' := d.trans (k.trans d.symm)
  refine ⟨e',?_,?_⟩
  · intro x
    let t := d x
    have ht : x = d.symm (t.1,t.2) := (d.symm_apply_apply x).symm
    have ht' : e' x = d.symm (e t.1+corr t.2,vmap t.2) := rfl
    rw [ht',hF,ht,hG,he,map_add,hc]
    abel
  · intro u
    change d.symm (k (d (d.symm (u,0)))) = _
    rw [d.apply_symm_apply]
    change d.symm (e u+corr 0,vmap 0) = _
    simp

/- Paper: Theorem 246 "Completeness of the linear and affine flags" (Section 3.2);
   Theorem 266 "Joint channel-positional classification" (Section 3.4). -/
/-- Complete coherent prefix transport, including heterogeneous block dimensions.
    The coefficient-side triangular equivalences preserve every earlier embedding;
    dualizing in the fixed coordinate spaces gives the causal state-side map.
    The zero initial coefficient space is the linear branch. An initial scalar
    coefficient with constant function is the affine branch. -/
theorem triangular_transport_complete
    {H' : ℕ → Type*} [∀ i, AddCommGroup (H' i)] [∀ i, Module ℝ (H' i)]
    (ρ : ∀ i, H' i →ₗ[ℝ] H' (i+1))
    (d : ∀ i, P (i+1) ≃ₗ[ℝ] P i × V i)
    (F G : ∀ i, P i →ₗ[ℝ] H' i)
    (f g : ∀ i, V i →ₗ[ℝ] H' (i+1))
    (hF : ∀ i u v, F (i+1) ((d i).symm (u,v)) = ρ i (F i u) + f i v)
    (hG : ∀ i u v, G (i+1) ((d i).symm (u,v)) = ρ i (G i u) + g i v)
    (h0 : F 0 = G 0) (N : ℕ) :
    (∀ i ≤ N, LinearMap.range (F i) = LinearMap.range (G i)) ↔
    ∃ e : ∀ i, P i ≃ₗ[ℝ] P i,
      e 0 = LinearEquiv.refl ℝ (P 0) ∧
      (∀ i ≤ N, ∀ x, G i x = F i (e i x)) ∧
      (∀ i < N, ∀ u, e (i+1) (prefixInclusion d i u) =
        prefixInclusion d i (e i u)) := by
  classical
  constructor
  · intro h
    let S (i : ℕ) := {e : P i ≃ₗ[ℝ] P i //
      i ≤ N → ∀ x, G i x = F i (e x)}
    let base : S 0 := ⟨LinearEquiv.refl ℝ _, by
      intro _ x
      simpa only [LinearEquiv.refl_apply] using congrArg (fun f => f x) h0.symm⟩
    have step (i : ℕ) (z : S i) :
        ∃ w : S (i+1), ∀ hi : i < N, ∀ u,
          w.val (prefixInclusion d i u) = prefixInclusion d i (z.val u) := by
      by_cases hi : i < N
      · obtain ⟨w,hw,hw'⟩ := extend_prefix_transport (d i)
          ((ρ i).comp (F i)) ((ρ i).comp (G i))
          (f i) (g i) (F (i+1)) (G (i+1)) (hF i) (hG i)
          z.val (fun u => congrArg (ρ i) (z.property (by omega) u))
          (h (i+1) (by omega))
        exact ⟨⟨w,fun _ => hw⟩,fun _ u => hw' u⟩
      · refine ⟨⟨LinearEquiv.refl ℝ _,?_⟩,?_⟩
        · intro hbad; omega
        · intro hbad; exact (hi hbad).elim
    let st : ∀ i, S i := fun i =>
      Nat.rec base (fun k z => Classical.choose (step k z)) i
    refine ⟨fun i => (st i).val,rfl,fun i hi => (st i).property hi,?_⟩
    intro i hi u
    exact Classical.choose_spec (step i (st i)) hi u
  · rintro ⟨e,_,he,_⟩ i hi
    apply le_antisymm
    · rintro z ⟨u,rfl⟩
      exact ⟨(e i).symm u, by rw [he i hi,(e i).apply_symm_apply]⟩
    · rintro z ⟨u,rfl⟩
      exact ⟨e i u,(he i hi u).symm⟩

/- Paper: Theorem 266 "Joint channel-positional classification" (Section 3.4). -/
/-- The same channel map acts on the whole table. Scalar positional mixing
    is the one-dimensional specialization of the coherent coefficient transport. -/
theorem shared_channel_position_complete
    (d : ∀ i, P (i+1) ≃ₗ[ℝ] P i × ℝ)
    (F G : ∀ i, P i →ₗ[ℝ] H)
    (f g : ℕ → ℝ →ₗ[ℝ] H)
    (hF : ∀ i u v, F (i+1) ((d i).symm (u,v)) = F i u + f i v)
    (hG : ∀ i u v, G (i+1) ((d i).symm (u,v)) = G i u + g i v)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (Allowed : Set (H ≃ₗ[ℝ] H)) (N : ℕ) :
    (∃ C ∈ Allowed, ∀ i ≤ N,
      LinearMap.range (C.toLinearMap.comp (F i)) = LinearMap.range (G i)) ↔
    (∃ C ∈ Allowed, ∃ e : ∀ i, P i ≃ₗ[ℝ] P i,
      e 0 = LinearEquiv.refl ℝ (P 0) ∧
      (∀ i ≤ N, ∀ x, G i x = C (F i (e i x))) ∧
      (∀ i < N, ∀ u,
        e (i+1) ((d i).symm (u,0)) = (d i).symm (e i u,0))) := by
  have hf (C : H ≃ₗ[ℝ] H) : ∀ i u v,
      (C.toLinearMap.comp (F (i+1))) ((d i).symm (u,v)) =
        (C.toLinearMap.comp (F i)) u + (C.toLinearMap.comp (f i)) v := by
    intro i u v
    change C (F (i+1) ((d i).symm (u,v))) = _
    rw [hF,map_add]; rfl
  have h0 (C : H ≃ₗ[ℝ] H) : C.toLinearMap.comp (F 0) = G 0 := by
    rw [hF0,hG0]; ext x; simp
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨e,hE,he,hp⟩ := (triangular_transport_complete (V := fun _ => ℝ) (H' := fun _ => H)
      (fun _ => LinearMap.id) d (fun i => C.toLinearMap.comp (F i)) G
      (fun i => C.toLinearMap.comp (f i)) g (hf C) hG (h0 C) N).1 h
    exact ⟨C,hC,e,hE,he,hp⟩
  · rintro ⟨C,hC,e,hE,he,hp⟩
    exact ⟨C,hC,(triangular_transport_complete (V := fun _ => ℝ) (H' := fun _ => H)
      (fun _ => LinearMap.id) d (fun i => C.toLinearMap.comp (F i)) G
      (fun i => C.toLinearMap.comp (f i)) g (hf C) hG (h0 C) N).2
      ⟨e,hE,he,hp⟩⟩


-- Instantiation for finite-dimensional spaces uses Module.IsReflexive.

def stateDualTransport {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.IsReflexive ℝ E] (e : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E) :
    E ≃ₗ[ℝ] E :=
  (Module.evalEquiv ℝ E).trans (e.dualMap.trans (Module.evalEquiv ℝ E).symm)

theorem stateDualTransport_pairing {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.IsReflexive ℝ E] (e : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E)
    (x : E) (φ : Module.Dual ℝ E) :
    φ (stateDualTransport e x)=e φ x := by
  change φ ((Module.evalEquiv ℝ E).symm
    (e.dualMap (Module.evalEquiv ℝ E x)))=_
  rw [Module.apply_evalEquiv_symm_apply] <;> rfl

/-- Prefix inclusions in the coefficient dual become causal prefix projections
    on the actual states. No independent transport is chosen per text. -/
theorem stateDualTransport_prefix {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [Module.IsReflexive ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [Module.IsReflexive ℝ E']
    (p : E' →ₗ[ℝ] E)
    (e : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E)
    (e' : Module.Dual ℝ E' ≃ₗ[ℝ] Module.Dual ℝ E')
    (h : ∀ φ,e' (p.dualMap φ)=p.dualMap (e φ)) :
    ∀ x,p (stateDualTransport e' x)=stateDualTransport e (p x) := by
  intro x
  apply (Module.evalEquiv ℝ E).injective
  ext φ
  change φ (p (stateDualTransport e' x))=φ (stateDualTransport e (p x))
  change p.dualMap φ (stateDualTransport e' x)=_
  rw [stateDualTransport_pairing, h, stateDualTransport_pairing]
  rfl

/-- State table agreement follows from coefficient table agreement by
    nondegeneracy of the evaluation pairing. -/
theorem stateDualTransport_agrees {E O : Type*}
    [AddCommGroup E] [Module ℝ E] [Module.IsReflexive ℝ E]
    (e : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E) (x y : O → E)
    (h : ∀ φ a,φ (y a)=e φ (x a)) :
    ∀ a,stateDualTransport e (x a)=y a := by
  intro a
  apply (Module.evalEquiv ℝ E).injective
  ext φ
  change φ (stateDualTransport e (x a))=φ (y a)
  rw [stateDualTransport_pairing,← h]

/- Paper: Theorem 246 "Completeness of the linear and affine flags" (Section 3.2);
   Proposition 261 "Complete invariants of general channel actions" (Section 3.4). -/
/-- Keeping the constant coefficient fixed makes a linear map of augmented
    states a genuine affine equivalence of their state spaces. -/
theorem augmented_transport_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))
    (h : ∀ x,(C x).1=x.1) :
    ∃ A : E ≃ₗ[ℝ] E, ∃ b : E,∀ x,(C (1,x)).2=A x+b := by
  have hi (z : ℝ×E) : (C.symm z).1=z.1 := by
    rw [← h (C.symm z),C.apply_symm_apply]
  let A : E ≃ₗ[ℝ] E :=
    { toFun := fun x => (C (0,x)).2
      invFun := fun y => (C.symm (0,y)).2
      left_inv := by
        intro x
        have hx : (0,(C (0,x)).2)=C (0,x) := by
          apply Prod.ext
          · exact (h (0,x)).symm
          · rfl
        change (C.symm (0,(C (0,x)).2)).2 = x
        rw [hx,C.symm_apply_apply]
      right_inv := by
        intro y
        have hy : (0,(C.symm (0,y)).2)=C.symm (0,y) := by
          apply Prod.ext
          · exact (hi (0,y)).symm
          · rfl
        change (C (0,(C.symm (0,y)).2)).2 = y
        rw [hy,C.apply_symm_apply]
      map_add' := by
        intro x y
        change (C (0,x+y)).2=(C (0,x)).2+(C (0,y)).2
        rw [show ((0,x+y) : ℝ×E)=(0,x)+(0,y) from by simp,map_add] <;> rfl
      map_smul' := by
        intro r x
        change (C (0,r•x)).2=r•(C (0,x)).2
        rw [show ((0,r•x) : ℝ×E)=r•(0,x) from by simp,map_smul]
        rfl }
  refine ⟨A,(C (1,0)).2,?_⟩
  intro x
  change (C (1,x)).2=(C (0,x)).2+(C (1,0)).2
  rw [show ((1,x) : ℝ×E)=(0,x)+(1,0) from by simp,map_add] <;> rfl

-- Evaluations on fixed labels.
-- These definitions are canonical evaluations on fixed labels, not a new model.

def coefficientTable {E O : Type*} [AddCommGroup E] [Module ℝ E]
    (x : O → E) : Module.Dual ℝ E →ₗ[ℝ] (O → ℝ) where
  toFun φ a := φ (x a)
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

def coefficientLabelRestriction {O O' : Type*} (r : O' → O) :
    (O → ℝ) →ₗ[ℝ] (O' → ℝ) where
  toFun f a := f (r a)
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

/-- Coefficient-side decomposition, induced by the fixed product of states. -/
def productDualEquiv {E B : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B] :
    Module.Dual ℝ (E×B) ≃ₗ[ℝ] (Module.Dual ℝ E × Module.Dual ℝ B) :=
  { toFun := fun φ => (φ.comp (LinearMap.inl ℝ E B),φ.comp (LinearMap.inr ℝ E B))
    invFun := fun p => p.1.comp (LinearMap.fst ℝ E B)+p.2.comp (LinearMap.snd ℝ E B)
    left_inv := by
      intro φ
      apply LinearMap.ext
      intro z
      change φ (z.1,0)+φ (0,z.2)=φ z
      calc
        φ (z.1,0)+φ (0,z.2) = φ ((z.1,0)+(0,z.2)) := (map_add φ _ _).symm
        _ = φ z := by congr 1; apply Prod.ext <;> simp
    right_inv := by
      intro p
      apply Prod.ext
      · ext x
        change p.1 x+p.2 0=p.1 x
        rw [map_zero,add_zero]
      · ext y
        change p.1 0+p.2 y=p.2 y
        rw [map_zero,zero_add]
    map_add' := by intro f g; rfl
    map_smul' := by intro c f; rfl }

def prefixCoefficientDecomp {E E' B : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup B] [Module ℝ B] (d : E' ≃ₗ[ℝ] E×B) :
    Module.Dual ℝ E' ≃ₗ[ℝ] (Module.Dual ℝ E × Module.Dual ℝ B) :=
  d.symm.dualMap.trans productDualEquiv

theorem prefixCoefficientDecomp_apply {E E' B : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup B] [Module ℝ B] (d : E' ≃ₗ[ℝ] E×B)
    (φ : Module.Dual ℝ E) (ψ : Module.Dual ℝ B) (z : E') :
    (prefixCoefficientDecomp d).symm (φ,ψ) z=φ (d z).1+ψ (d z).2 := rfl

def prefixStateProjection {E E' B : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup B] [Module ℝ B] (d : E' ≃ₗ[ℝ] E×B) : E' →ₗ[ℝ] E :=
  (LinearMap.fst ℝ E B).comp d.toLinearMap

theorem prefixCoefficientDecomp_inclusion {E E' B : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup B] [Module ℝ B] (d : E' ≃ₗ[ℝ] E×B)
    (φ : Module.Dual ℝ E) :
    (prefixCoefficientDecomp d).symm (φ,0)=(prefixStateProjection d).dualMap φ := by
  ext z
  rw [prefixCoefficientDecomp_apply]
  change φ (d z).1+0=φ (d z).1
  abel

/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2);
   Theorem 246 "Completeness of the linear and affine flags" (Section 3.2). -/
/-- Exact range of the table evaluation in any finite coordinate system:
    the functional span of its coordinate functions. -/
theorem coefficientTable_range_eq_span {O J : Type*} [Fintype J]
    (x : O → J → ℝ) :
    LinearMap.range (coefficientTable x) = Submodule.span ℝ (coordinates x) := by
  classical
  let b (j : J) : J → ℝ := fun k => if k=j then 1 else 0
  have hsum (z : J → ℝ) : (∑ j,z j • b j)=z := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  apply le_antisymm
  · rintro f ⟨φ,rfl⟩
    have he : coefficientTable x φ=∑ j,φ (b j) • (fun a : O => x a j) := by
      funext a
      change φ (x a)=_
      calc
        φ (x a) = φ (∑ j,x a j • b j) := congrArg φ (hsum (x a)).symm
        _ = ∑ j,φ (b j)*x a j := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul]
          exact mul_comm _ _
        _ = _ := by simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact (Submodule.span ℝ (coordinates x)).sum_mem fun j _ =>
      (Submodule.span ℝ (coordinates x)).smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.2
    rintro f ⟨j,rfl⟩
    let φ : Module.Dual ℝ (J → ℝ) :=
      { toFun := fun z => z j
        map_add' := by intro a b; rfl
        map_smul' := by intro c a; rfl }
    exact ⟨φ,rfl⟩

/- Paper: Theorem 246 "Completeness of the linear and affine flags" (Section 3.2). -/
/-- Full state-side theorem for typed prefixes and shared label restrictions.
    The prefix maps are the actual product projections. Every earlier chosen
    block is reused at all later labels (including pooled lengths). -/
theorem state_table_causal_complete
    {E B : ℕ → Type*} {O : ℕ → Type*}
    [∀ i,AddCommGroup (E i)] [∀ i,Module ℝ (E i)]
    [∀ i,FiniteDimensional ℝ (E i)] [∀ i,Module.IsReflexive ℝ (E i)]
    [∀ i,FiniteDimensional ℝ (Module.Dual ℝ (E i))]
    [∀ i,AddCommGroup (B i)] [∀ i,Module ℝ (B i)]
    [∀ i,FiniteDimensional ℝ (Module.Dual ℝ (B i))]
    (d : ∀ i,E (i+1) ≃ₗ[ℝ] E i×B i)
    (r : ∀ i,O (i+1) → O i)
    (x y : ∀ i,O i → E i)
    (hx : ∀ i a,prefixStateProjection (d i) (x (i+1) a)=x i (r i a))
    (hy : ∀ i a,prefixStateProjection (d i) (y (i+1) a)=y i (r i a))
    (h0 : x 0=y 0) (N : ℕ) :
    (∀ i≤N,LinearMap.range (coefficientTable (x i))=
      LinearMap.range (coefficientTable (y i))) ↔
    ∃ C : ∀ i,E i ≃ₗ[ℝ] E i,
      C 0=LinearEquiv.refl ℝ (E 0) ∧
      (∀ i≤N,∀ a,C i (x i a)=y i a) ∧
      ∀ i<N,∀ z,prefixStateProjection (d i) (C (i+1) z)=
        C i (prefixStateProjection (d i) z) := by
  classical
  let D (i : ℕ) := prefixCoefficientDecomp (d i)
  let ρ (i : ℕ) := coefficientLabelRestriction (r i)
  let F (i : ℕ) := coefficientTable (x i)
  let G (i : ℕ) := coefficientTable (y i)
  let f (i : ℕ) := coefficientTable (fun a => (d i (x (i+1) a)).2)
  let g (i : ℕ) := coefficientTable (fun a => (d i (y (i+1) a)).2)
  have hF (i : ℕ) (u : Module.Dual ℝ (E i)) (v : Module.Dual ℝ (B i)) :
      F (i+1) ((D i).symm (u,v))=ρ i (F i u)+f i v := by
    funext a
    change (prefixCoefficientDecomp (d i)).symm (u,v) (x (i+1) a)=
      u (x i (r i a))+v (d i (x (i+1) a)).2
    rw [prefixCoefficientDecomp_apply]
    have he := hx i a
    change (d i (x (i+1) a)).1=x i (r i a) at he
    rw [he]
  have hG (i : ℕ) (u : Module.Dual ℝ (E i)) (v : Module.Dual ℝ (B i)) :
      G (i+1) ((D i).symm (u,v))=ρ i (G i u)+g i v := by
    funext a
    change (prefixCoefficientDecomp (d i)).symm (u,v) (y (i+1) a)=
      u (y i (r i a))+v (d i (y (i+1) a)).2
    rw [prefixCoefficientDecomp_apply]
    have he := hy i a
    change (d i (y (i+1) a)).1=y i (r i a) at he
    rw [he]
  have hFG0 : F 0=G 0 := by change coefficientTable (x 0)=coefficientTable (y 0); rw [h0]
  constructor
  · intro h
    obtain ⟨e,he0,he,hpres⟩ := (triangular_transport_complete
      (P := fun i => Module.Dual ℝ (E i)) (V := fun i => Module.Dual ℝ (B i))
      (H' := fun i => O i → ℝ) ρ D F G f g hF hG hFG0 N).1 h
    refine ⟨fun i => stateDualTransport (e i),?_,?_,?_⟩
    · ext z
      apply (Module.evalEquiv ℝ (E 0)).injective
      ext φ
      change φ (stateDualTransport (e 0) z)=φ z
      rw [stateDualTransport_pairing,he0] <;> rfl
    · intro i hi a
      exact stateDualTransport_agrees (e i) (x i) (y i)
        (fun φ b => congrFun (he i hi φ) b) a
    · intro i hi z
      apply stateDualTransport_prefix (prefixStateProjection (d i)) (e i) (e (i+1)) _ z
      intro φ
      have hh := hpres i hi φ
      change e (i+1) ((prefixCoefficientDecomp (d i)).symm (φ,0))=
        (prefixCoefficientDecomp (d i)).symm (e i φ,0) at hh
      simpa only [prefixCoefficientDecomp_inclusion] using hh
  · rintro ⟨C,_,hC,_⟩ i hi
    have he (φ : Module.Dual ℝ (E i)) :
        coefficientTable (y i) φ=coefficientTable (x i) ((C i).dualMap φ) := by
      funext a
      change φ (y i a)=φ (C i (x i a))
      rw [hC i hi a]
    apply le_antisymm
    · rintro z ⟨φ,rfl⟩
      exact ⟨(C i).dualMap.symm φ,by rw [he,(C i).dualMap.apply_symm_apply]⟩
    · rintro z ⟨φ,rfl⟩
      exact ⟨(C i).dualMap φ,(he φ).symm⟩

/- Paper: Theorem 246 "Completeness of the linear and affine flags" (Section 3.2). -/
/-- Preservation of the constant augmented coordinate propagates through the
    actual prefix projection chain. Together with augmented_transport_affine
    this yields the affine branch without a second independent construction. -/
theorem augmented_prefix_preserves_constant
    {E : ℕ → Type*} [∀ i,AddCommGroup (E i)] [∀ i,Module ℝ (E i)]
    (p : ∀ i,E (i+1) →ₗ[ℝ] E i) (s : ∀ i,E i →ₗ[ℝ] ℝ)
    (hs : ∀ i,s (i+1)=(s i).comp (p i))
    (C : ∀ i,E i ≃ₗ[ℝ] E i) (h0 : C 0=LinearEquiv.refl ℝ (E 0))
    (N : ℕ) (hc : ∀ i<N,∀ x,p i (C (i+1) x)=C i (p i x)) :
    ∀ i≤N,∀ x,s i (C i x)=s i x := by
  intro i
  induction i with
  | zero => intro _ x; rw [h0]; rfl
  | succ i ih =>
    intro hi x
    rw [hs i]
    change s i (p i (C (i+1) x))=s i (p i x)
    rw [hc i (by omega),ih (by omega)]


/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2);
   Theorem 246 "Completeness of the linear and affine flags" (Section 3.2). -/
/-- Evaluation of all linear functionals on the augmented state (1,x)
    is exactly the original affine span, not an additional invariant. -/
theorem affineAugmented_range_eq {O J : Type*} [Fintype J] (x : O → J → ℝ) :
    LinearMap.range (coefficientTable (fun a => ((1:ℝ),x a)))=affineSpace x := by
  apply le_antisymm
  · rintro h ⟨φ,rfl⟩
    let ψ := φ.comp (LinearMap.inr ℝ ℝ (J → ℝ))
    have hf : coefficientTable x ψ∈Submodule.span ℝ (coordinates x) := by
      rw [← coefficientTable_range_eq_span x]
      exact ⟨ψ,rfl⟩
    have hM : coefficientTable x ψ∈affineSpace x :=
      Submodule.span_mono Set.subset_union_left hf
    have h1 : (1 : O → ℝ)∈affineSpace x :=
      Submodule.subset_span (Or.inr rfl)
    have he : coefficientTable (fun a => ((1:ℝ),x a)) φ =
        φ (1,0) • (1 : O → ℝ)+coefficientTable x ψ := by
      funext a
      change φ (1,x a)=φ (1,0)*1+φ (0,x a)
      rw [mul_one,← map_add]
      congr 1
      apply Prod.ext <;> simp
    rw [he]
    exact (affineSpace x).add_mem ((affineSpace x).smul_mem _ h1) hM
  · apply Submodule.span_le.2
    rintro h (⟨j,rfl⟩|h1)
    · let φ : Module.Dual ℝ (ℝ×(J→ℝ)) :=
        { toFun := fun z => z.2 j
          map_add' := by intro a b; rfl
          map_smul' := by intro c a; rfl }
      exact ⟨φ,rfl⟩
    · have he : h=1 := h1
      subst h
      exact ⟨LinearMap.fst ℝ ℝ (J→ℝ),rfl⟩

end
end LTIntRelease.LTInt.P03
