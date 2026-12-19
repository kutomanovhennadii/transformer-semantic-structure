/- Operational factorization and semantic capacity.
Related numbered paper statements: 159, 166, 169, 171, 172, 176, 179, 182, 198, 203, 205, 229, 234, 236, 241, 243. -/
import LTIntRelease.Chapter04.Core.Operator
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace LTIntRelease.LTInt.P03
open Topology
noncomputable section

-- E22: necessity of the simultaneous flags and product (full sufficiency:
-- the compatible extension and gluing argument in the scientific text).
/- Paper statements 159 (full), 205 (partial). -/
theorem joint_reader_flags {U W Y : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y] [Module ℝ Y]
    (v v' : U →ₗ[ℝ] W) (r r' : W →ₗ[ℝ] Y)
    (e : W ≃ₗ[ℝ] W) (F : Submodule ℝ W)
    (hv : ∀ u, v' u = e (v u)) (hr : ∀ w, r' (e w) = r w)
    (hF : ∀ w, e w ∈ F ↔ w ∈ F) :
    F.comap v = F.comap v' ∧ F.map r = F.map r' ∧ r.comp v = r'.comp v' := by
  refine ⟨?_, ?_, ?_⟩
  · ext u
    change v u ∈ F ↔ v' u ∈ F
    rw [hv]
    exact (hF _).symm
  · apply le_antisymm
    · rintro y ⟨w,hw,rfl⟩
      exact ⟨e w,(hF w).2 hw,hr w⟩
    · rintro y ⟨w,hw,rfl⟩
      have hm : e.symm w ∈ F := (hF _).1 (by simpa using hw)
      exact ⟨e.symm w,hm,by simpa using (hr (e.symm w)).symm⟩
  · ext u
    change r (v u) = r' (v' u)
    rw [hv,hr]

-- E281: the exact simultaneous translation orbit, not its coordinate projections.
/- Paper statements 166 (partial), 169 (partial), 203 (partial). -/
theorem joint_shift_orbit {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : Submodule ℝ W) (x y : W) :
    (∃ z ∈ L, y = x + z) ↔ L.mkQ y = L.mkQ x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    apply (sub_mem_iff_quot_eq L _ _).1
    convert hz using 1 <;> abel
  · intro h
    refine ⟨y-x,(sub_mem_iff_quot_eq L _ _).2 h,?_⟩
    abel

-- E28: conjugation of a translation by a linear coordinate change.
/- Paper statement 169 (partial). -/
theorem translation_conjugate {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : W ≃ₗ[ℝ] W) (x z : W) :
    e (e.symm x + z) = x + e z := by
  rw [map_add,e.apply_symm_apply]

-- E72: equality of fibers classifies quotient maps up to homeomorphism.
/- Paper statements 172 (partial), 205 (partial). -/
theorem quotient_homeomorph_iff {O X Y : Type*}
    [TopologicalSpace O] [TopologicalSpace X] [TopologicalSpace Y]
    (p : O → X) (q : O → Y) (hp : IsQuotientMap p) (hq : IsQuotientMap q) :
    SameFibers p q ↔ ∃ e : X ≃ₜ Y, ∀ a, e (p a) = q a := by
  classical
  constructor
  · intro h
    let pick (x : X) : O := Classical.choose (hp.surjective x)
    have hpick (x : X) : p (pick x) = x := Classical.choose_spec (hp.surjective x)
    let f (x : X) : Y := q (pick x)
    have hf (a : O) : f (p a) = q a := (h _ _).1 (hpick _)
    have hi : Function.Injective f := by
      intro x y hxy
      exact (hpick x).symm.trans (((h _ _).2 hxy).trans (hpick y))
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨a,ha⟩ := hq.surjective y
      exact ⟨p a,(hf a).trans ha⟩
    let e : X ≃ Y := Equiv.ofBijective f ⟨hi,hs⟩
    have he (a : O) : e (p a) = q a := hf a
    have hei (a : O) : e.symm (q a) = p a := by
      rw [← he a,e.symm_apply_apply]
    have hcont : Continuous e := hp.continuous_iff.2 (by
      have hh : (fun a => e (p a)) = q := funext he
      change Continuous (fun a => e (p a))
      rw [hh]
      exact hq.continuous)
    have hconti : Continuous e.symm := hq.continuous_iff.2 (by
      have hh : (fun a => e.symm (q a)) = p := funext hei
      change Continuous (fun a => e.symm (q a))
      rw [hh]
      exact hp.continuous)
    exact ⟨⟨e,hcont,hconti⟩,he⟩
  · rintro ⟨e,he⟩ a b
    constructor
    · intro h
      rw [← he a,← he b,h]
    · intro h
      apply e.injective
      rw [he a,he b,h]

-- E73: cancellation on the entire next interface, not just on selected traces.
/- Paper statements 172 (partial), 182 (partial), 198 (partial). -/
theorem full_diagram_cancel {O X X' Y Y' : Type*}
    (p : O → X) (q : O → X') (f : X → Y) (g : X' → Y')
    (c : X → X') (d : Y → Y') (hp : Function.Surjective p)
    (hc : ∀ a,c (p a) = q a) (hd : ∀ a,d (f (p a)) = g (q a)) :
    ∀ x,d (f x) = g (c x) := by
  intro x
  obtain ⟨a,rfl⟩ := hp x
  rw [hc,hd]

-- E12: every continuous invariant is constant on an orbit closure.
/- Paper statement 171 (full). -/
theorem continuous_constant_on_closure {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    (S : Set X) (f : X → Y) (y : Y) (hf : Continuous f)
    (h : ∀ x ∈ S, f x = y) (x : X) (hx : x ∈ closure S) : f x = y := by
  have hsub : S ⊆ f ⁻¹' {y} := by intro a ha; exact h a ha
  have hcl : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf
  exact closure_minimal hsub hcl hx

-- E97: coordinate factorization in both directions yields inverse maps.
/- Paper statement 176 (partial). -/
theorem mutual_factor_inverse {O X Y : Type*}
    (p : O → X) (q : O → Y) (c : X → Y) (d : Y → X)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hc : ∀ a,c (p a) = q a) (hd : ∀ a,d (q a) = p a) :
    Function.LeftInverse d c ∧ Function.RightInverse d c := by
  constructor
  · intro x; obtain ⟨a,rfl⟩ := hp x; rw [hc,hd]
  · intro y; obtain ⟨a,rfl⟩ := hq y; rw [hd,hc]

-- E278: equality of ideals from the two actual factorization certificates.
/- Paper statement 179 (partial). -/
theorem fiber_ideal_transport {R J K : Type*} [CommRing R]
    (p : J → R) (q : K → R)
    (hp : ∀ i,p i ∈ Ideal.span (Set.range q))
    (hq : ∀ i,q i ∈ Ideal.span (Set.range p)) :
    Ideal.span (Set.range p) = Ideal.span (Set.range q) := by
  apply le_antisymm
  · apply Ideal.span_le.2
    rintro _ ⟨i,rfl⟩
    exact hp i
  · apply Ideal.span_le.2
    rintro _ ⟨i,rfl⟩
    exact hq i

-- E279: a formal polynomial certificate of unequal local multiplicities.
/- Paper statement 179 (partial). -/
theorem cubic_ninth_ideals_ne :
    Ideal.span ({(Polynomial.X : Polynomial ℝ)^3} : Set (Polynomial ℝ)) ≠
    Ideal.span ({(Polynomial.X : Polynomial ℝ)^9} : Set (Polynomial ℝ)) := by
  intro h
  have hm : (Polynomial.X : Polynomial ℝ)^3 ∈
      Ideal.span ({(Polynomial.X : Polynomial ℝ)^9} : Set (Polynomial ℝ)) := by
    rw [← h]
    exact Ideal.subset_span (by simp)
  have hd := Ideal.mem_span_singleton.mp hm
  have hn : (Polynomial.X : Polynomial ℝ)^3 ≠ 0 := by simp
  have hdeg := Polynomial.natDegree_le_of_dvd hd hn
  norm_num [Polynomial.natDegree_X_pow] at hdeg

-- E126: quotienting the first-derivative image removes the coordinate
-- acceleration in the second chain rule.
/- Paper statements 179 (partial), 229 (partial), 234 (partial), 243 (partial). -/
theorem intrinsic_second_transport {E E' Y Y' : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Y'] [Module ℝ Y']
    (L : E →ₗ[ℝ] Y) (L' : E' →ₗ[ℝ] Y') (A : E →ₗ[ℝ] E')
    (B : Y →ₗ[ℝ] Y') (H : E → E → Y) (H' : E' → E' → Y')
    (S : E → E → E') (T : Y → Y → Y')
    (v w : E) (hv : L v = 0) (hw : L w = 0) (ht : T 0 0 = 0)
    (hchain : H' (A v) (A w) + L' (S v w) = B (H v w) + T (L v) (L w)) :
    (LinearMap.range L').mkQ (H' (A v) (A w)) =
      (LinearMap.range L').mkQ (B (H v w)) := by
  rw [hv,hw,ht,add_zero] at hchain
  apply (sub_mem_iff_quot_eq (LinearMap.range L') _ _).1
  refine ⟨-(S v w),?_⟩
  rw [map_neg,← hchain]
  abel

-- E195: the entire tied affine parameter family is preserved iff its
-- translation space and the translated base point are preserved.
def affineCoset {W : Type*} [AddCommGroup W] [Module ℝ W]
    (V : Submodule ℝ W) (p : W) : Set W := {x | x-p ∈ V}

/- Paper statement 205 (partial). -/
theorem tied_affine_family_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (V : Submodule ℝ W) (p t : W) (e : W ≃ₗ[ℝ] W) :
    (fun x => e x + t) '' affineCoset V p = affineCoset V p ↔
      V.map e.toLinearMap = V ∧ e p+t-p ∈ V := by
  constructor
  · intro h
    have hp : p ∈ affineCoset V p := by change p-p ∈ V; simp
    have hbase : e p+t-p ∈ V := by
      have hm : e p+t ∈ (fun x => e x+t) '' affineCoset V p := ⟨p,hp,rfl⟩
      rw [h] at hm
      exact hm
    refine ⟨le_antisymm ?_ ?_,hbase⟩
    · rintro z ⟨v,hv,rfl⟩
      have hvp : p+v ∈ affineCoset V p := by
        change p+v-p ∈ V
        convert hv using 1 <;> abel
      have hm : e (p+v)+t ∈ (fun x => e x+t) '' affineCoset V p := ⟨p+v,hvp,rfl⟩
      rw [h] at hm
      change e (p+v)+t-p ∈ V at hm
      have hdiff := V.sub_mem hm hbase
      change e v ∈ V
      rw [map_add] at hdiff
      convert hdiff using 1 <;> abel
    · intro v hv
      have hm : p+v ∈ affineCoset V p := by
        change p+v-p ∈ V
        convert hv using 1 <;> abel
      rw [← h] at hm hp
      obtain ⟨x,hx,hx'⟩ := hm
      obtain ⟨y,hy,hy'⟩ := hp
      refine ⟨x-y,?_,?_⟩
      · change x-p ∈ V at hx
        change y-p ∈ V at hy
        convert V.sub_mem hx hy using 1 <;> abel
      · change e (x-y) = v
        change e x+t=p+v at hx'
        change e y+t=p at hy'
        rw [map_sub]
        calc
          e x-e y = (e x+t)-(e y+t) := by abel
          _ = v := by rw [hx',hy']; abel
  · rintro ⟨hV,hbase⟩
    apply Set.Subset.antisymm
    · rintro z ⟨x,hx,rfl⟩
      change x-p ∈ V at hx
      have hm : e (x-p) ∈ V := by
        rw [← hV]
        exact ⟨x-p,hx,rfl⟩
      change e x+t-p ∈ V
      rw [map_sub] at hm
      convert V.add_mem hm hbase using 1 <;> abel
    · intro z hz
      change z-p ∈ V at hz
      have hm : z-p-(e p+t-p) ∈ V.map e.toLinearMap := by
        rw [hV]
        exact V.sub_mem hz hbase
      obtain ⟨v,hv,he⟩ := hm
      refine ⟨p+v,?_,?_⟩
      · change p+v-p ∈ V
        convert hv using 1 <;> abel
      · change e (p+v)+t=z
        change e v=z-p-(e p+t-p) at he
        rw [map_add,he]
        abel

-- E211: simultaneous base and fiber compatibility for arbitrary skew products.
theorem skew_product_iff {A A' K K' : Type*} [Add K] [Add K'] [Nonempty K]
    (f : A → A) (g : A' → A') (b : A → K) (b' : A' → K')
    (c d : A → A') (ψ χ : A → K → K') :
    (∀ a z,(d (f a),χ (f a) (z+b a)) =
        (g (c a),ψ a z+b' (c a))) ↔
      (∀ a,d (f a)=g (c a)) ∧
      (∀ a z,χ (f a) (z+b a)=ψ a z+b' (c a)) := by
  constructor
  · intro h
    let z : K := Classical.choice inferInstance
    exact ⟨fun a => congrArg Prod.fst (h a z),fun a z => congrArg Prod.snd (h a z)⟩
  · rintro ⟨h1,h2⟩ a z
    exact Prod.ext (h1 a) (h2 a z)

-- E103: exact residual space after removing an idempotent projection.
/- Paper statements 236 (partial), 241 (partial). -/
theorem projected_removal_exact {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : Submodule ℝ W) (P : W →ₗ[ℝ] W)
    (hP : ∀ x, P (P x) = P x) (hB : ∀ x ∈ B, P x ∈ B) :
    B.map (LinearMap.id-P) = B ⊓ LinearMap.ker P := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    change x-P x ∈ B ∧ P (x-P x)=0
    exact ⟨B.sub_mem hx (hB x hx),by rw [map_sub,hP,sub_self]⟩
  · intro x hx
    have hk : P x=0 := hx.2
    exact ⟨x,hx.1,by change x-P x=x; rw [hk,sub_zero]⟩

-- E110: the actual linearized response is unchanged under a jointly
-- compensated invertible change of state coordinates.
/- Paper statements 229 (partial), 234 (partial), 236 (partial), 241 (partial), 243 (partial). -/
theorem reader_response_transport {H W W' Y : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] [AddCommGroup Y] [Module ℝ Y]
    (X : H →ₗ[ℝ] W) (X' : H →ₗ[ℝ] W')
    (J : W →ₗ[ℝ] Y) (J' : W' →ₗ[ℝ] Y)
    (e : W ≃ₗ[ℝ] W') (hX : X'=e.toLinearMap.comp X)
    (hJ : J'.comp e.toLinearMap=J) :
    J'.comp X'=J.comp X := by
  rw [hX,← LinearMap.comp_assoc,hJ]

end
end LTIntRelease.LTInt.P03
