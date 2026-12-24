/- Operational factorization and semantic capacity.
In the paper: Sections 3.3, 3.4, 3.7, 4.2; Appendix C.8.
Related paper statements: Theorem 256, Proposition 261, Theorem 266, Remark 305, Theorem 343,
  Lemma 812. -/
import LTIntRelease.Chapter04.Core.JointExtension
import LTIntRelease.Chapter04.Core.Supplement

namespace LTIntRelease.LTInt.P03
noncomputable section

variable {U W Y : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup Y] [Module ℝ Y]

private def quotientTransport (A B : Submodule ℝ U) (h : A = B) :
    (U ⧸ A) ≃ₗ[ℝ] (U ⧸ B) := by
  subst B
  exact LinearEquiv.refl ℝ _

private theorem quotientTransport_mk (A B : Submodule ℝ U) (h : A = B)
    (u : U) :
    quotientTransport A B h (A.mkQ u) = B.mkQ u := by
  subst B
  rfl

/- Paper: Theorem 256 "Complete marked flag invariant" (Section 3.3);
   Proposition 261 "Complete invariants of general channel actions" (Section 3.4). -/
/-- Equality of kernels induces the prescribed equivalence of image spaces. -/
theorem linear_range_equiv_of_ker (v v' : U →ₗ[ℝ] W)
    (h : LinearMap.ker v = LinearMap.ker v') :
    ∃ c : LinearMap.range v ≃ₗ[ℝ] LinearMap.range v',
      ∀ u, c ⟨v u,⟨u,rfl⟩⟩ = ⟨v' u,⟨u,rfl⟩⟩ := by
  let c := v.quotKerEquivRange.symm.trans
    ((quotientTransport (LinearMap.ker v) (LinearMap.ker v') h).trans
      v'.quotKerEquivRange)
  refine ⟨c,?_⟩
  intro u
  change v'.quotKerEquivRange
    (quotientTransport (LinearMap.ker v) (LinearMap.ker v') h
      (v.quotKerEquivRange.symm (v.quotKerEquivRange ((LinearMap.ker v).mkQ u)))) = _
  rw [LinearEquiv.symm_apply_apply,quotientTransport_mk] <;> rfl

-- Restrict the ambient equivalence to a specified intersection inside a flag term.
private def restrictIntersection (E : W ≃ₗ[ℝ] W) (S S' F : Submodule ℝ W)
    (hS : ∀ x, E x ∈ S' ↔ x ∈ S)
    (hF : ∀ x, x ∈ S → (E x ∈ F ↔ x ∈ F)) :
    S.comap F.subtype ≃ₗ[ℝ] S'.comap F.subtype :=
  { toFun := fun x =>
      ⟨⟨E x.val.val,(hF _ x.property).2 x.val.property⟩,(hS _).2 x.property⟩
    invFun := fun y =>
      have hs : E.symm y.val.val ∈ S :=
        (hS _).1 (by rw [E.apply_symm_apply]; exact y.property)
      ⟨⟨E.symm y.val.val,(hF _ hs).1
        (by rw [E.apply_symm_apply]; exact y.val.property)⟩,hs⟩
    left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; simp
    right_inv := by intro x; apply Subtype.ext; apply Subtype.ext; simp
    map_add' := by intro x y; apply Subtype.ext; apply Subtype.ext; exact map_add E _ _
    map_smul' := by intro a x; apply Subtype.ext; apply Subtype.ext; exact map_smul E _ _ }

-- Glue an already prescribed ambient map on S and a map on a flag term F.
-- No hypothesis that S and F have trivial intersection is made.
private theorem glue_flag_step (r s : W →ₗ[ℝ] Y)
    (E : W ≃ₗ[ℝ] W) (S S' F : Submodule ℝ W)
    (hS : ∀ x, E x ∈ S' ↔ x ∈ S)
    (hF : ∀ x, x ∈ S → (E x ∈ F ↔ x ∈ F))
    (hE : ∀ x, s (E x) = r x)
    (hR : LinearMap.range r = LinearMap.range s)
    (d : F ≃ₗ[ℝ] F)
    (hd : ∀ y : F, s (d y : W) = r (y : W))
    (hag : ∀ x : F, (x : W) ∈ S → (d x : W) = E (x : W)) :
    ∃ E' : W ≃ₗ[ℝ] W,
      (∀ x ∈ S, E' x = E x) ∧
      (∀ y : F, E' (y : W) = (d y : W)) ∧
      ∀ x, s (E' x) = r x := by
  let L : (S × F) →ₗ[ℝ] W :=
    { toFun := fun x => (x.1 : W)+(x.2 : W)
      map_add' := by intro x y; change _ + _ + (_ + _) = _; abel
      map_smul' := by intro a x; change a • (x.1 : W)+a • (x.2 : W) =
        a • ((x.1 : W)+(x.2 : W)); rw [smul_add] }
  let L' : (S × F) →ₗ[ℝ] W :=
    { toFun := fun x => E (x.1 : W)+(d x.2 : W)
      map_add' := by
        intro x y
        change E ((x.1 : W)+(y.1 : W))+(d (x.2+y.2) : W) = _
        rw [map_add,map_add]
        change _ + (_+_) = _
        abel
      map_smul' := by
        intro a x
        change E (a • (x.1 : W))+(d (a • x.2) : W) = _
        rw [map_smul,map_smul]
        change _ + _ = a • (E (x.1 : W)+(d x.2 : W))
        rw [smul_add] <;> rfl }
  have hk : LinearMap.ker L = LinearMap.ker L' := by
    ext x
    change (x.1 : W)+(x.2 : W)=0 ↔ E (x.1 : W)+(d x.2 : W)=0
    constructor
    · intro h
      have he : (x.1 : W) = -(x.2 : W) := by
        calc
          (x.1 : W)=((x.1 : W)+(x.2 : W))-(x.2 : W) := by abel
          _ = -(x.2 : W) := by rw [h]; simp
      have hs : ((-x.2 : F) : W) ∈ S := by
        change -(x.2 : W) ∈ S
        rw [← he]; exact x.1.property
      have ha := hag (-x.2) hs
      change (d (-x.2) : W) = E (-(x.2 : W)) at ha
      rw [he,← ha,map_neg]
      change -(d x.2 : W)+(d x.2 : W)=0
      abel
    · intro h
      have he : E (x.1 : W) = -(d x.2 : W) := by
        calc
          E (x.1 : W)=(E (x.1 : W)+(d x.2 : W))-(d x.2 : W) := by abel
          _ = -(d x.2 : W) := by rw [h]; simp
      have hf : (x.1 : W) ∈ F := (hF _ x.1.property).1
        (by rw [he]; exact F.neg_mem (d x.2).property)
      let t : F := ⟨x.1,hf⟩
      have hd0 : d t = -d x.2 := Subtype.ext ((hag t x.1.property).trans he)
      have ht : t = -x.2 := d.injective (by rw [map_neg]; exact hd0)
      have ht' := congrArg Subtype.val ht
      change (x.1 : W)=-(x.2 : W) at ht'
      rw [ht']; abel
  obtain ⟨c,hc⟩ := linear_range_equiv_of_ker L L' hk
  have hread (z : LinearMap.range L) : s (c z : W) = r (z : W) := by
    obtain ⟨x,hx⟩ := z.property
    have hz : z = (⟨L x,⟨x,rfl⟩⟩ : LinearMap.range L) := Subtype.ext hx.symm
    rw [hz,hc]
    change s (E (x.1 : W)+(d x.2 : W)) = r ((x.1 : W)+(x.2 : W))
    rw [map_add,map_add,hE,hd]
  obtain ⟨E',hExt,hR'⟩ := extend_reader_equiv r s
    (LinearMap.range L) (LinearMap.range L') c hR hread
  have hex (x : S × F) : E' (L x) = L' x := by
    have he := hExt ⟨L x,⟨x,rfl⟩⟩
    rw [hc] at he
    exact he
  refine ⟨E',?_,?_,hR'⟩
  · intro x hx
    simpa [L,L'] using hex (⟨x,hx⟩,0)
  · intro y
    simpa [L,L'] using hex (0,y)

-- Range images on the fixed external output are equal precisely as subspaces.
private theorem range_restricted_reader (r : W →ₗ[ℝ] Y) (F : Submodule ℝ W) :
    LinearMap.range (r.comp F.subtype) = F.map r := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩

/- Paper: Theorem 256 "Complete marked flag invariant" (Section 3.3);
   Theorem 266 "Joint channel-positional classification" (Section 3.4);
   Remark 305 "Vertices of modern decoders" (Section 3.7);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Lemma 812 "Reduction of vertices" (Appendix C.8). -/
/-- Complete invariant of a fixed flag, an input table and the joint reader.
    No full-rank assumption. Input and output coordinates are fixed. -/
theorem joint_flag_complete (v v' : U →ₗ[ℝ] W) (r r' : W →ₗ[ℝ] Y)
    (F : ℕ → Submodule ℝ W) (N : ℕ) (hmono : Monotone F)
    (h0 : F 0 = ⊥) (hN : F N = ⊤) :
    ((∀ i ≤ N, (F i).comap v = (F i).comap v' ∧
      (F i).map r = (F i).map r') ∧ r.comp v = r'.comp v') ↔
    ∃ E : W ≃ₗ[ℝ] W, (∀ u, v' u = E (v u)) ∧
      (∀ w, r' (E w) = r w) ∧ (∀ i ≤ N, ∀ w, E w ∈ F i ↔ w ∈ F i) := by
  constructor
  · rintro ⟨hflags,hcomp⟩
    have hk : LinearMap.ker v = LinearMap.ker v' := by
      have h := (hflags 0 (Nat.zero_le N)).1
      rw [h0] at h
      ext u
      change v u = 0 ↔ v' u = 0
      have he : u ∈ (⊥ : Submodule ℝ W).comap v ↔
          u ∈ (⊥ : Submodule ℝ W).comap v' := by rw [h]
      simpa using he
    have hr : LinearMap.range r = LinearMap.range r' := by
      -- Use the top flag term; the following explicit argument avoids
      -- dependence on a particular lemma name for map_top.
      apply le_antisymm
      · rintro y ⟨w,rfl⟩
        have hm : r w ∈ (F N).map r := ⟨w,by rw [hN]; trivial,rfl⟩
        rw [(hflags N le_rfl).2] at hm
        obtain ⟨z,hz,he⟩ := hm
        exact ⟨z,he⟩
      · rintro y ⟨w,rfl⟩
        have hm : r' w ∈ (F N).map r' := ⟨w,by rw [hN]; trivial,rfl⟩
        rw [← (hflags N le_rfl).2] at hm
        obtain ⟨z,hz,he⟩ := hm
        exact ⟨z,he⟩
    obtain ⟨c,hc⟩ := linear_range_equiv_of_ker v v' hk
    have hread (z : LinearMap.range v) : r' (c z : W) = r (z : W) := by
      obtain ⟨u,hu⟩ := z.property
      have hz : z = (⟨v u,⟨u,rfl⟩⟩ : LinearMap.range v) := Subtype.ext hu.symm
      rw [hz,hc]
      exact (congrArg (fun f : U →ₗ[ℝ] Y => f u) hcomp).symm
    obtain ⟨E0,hE0,hr0⟩ := extend_reader_equiv r r'
      (LinearMap.range v) (LinearMap.range v') c hr hread
    have hv0 (u : U) : v' u = E0 (v u) := by
      have he := hE0 ⟨v u,⟨u,rfl⟩⟩
      rw [hc] at he
      exact he.symm
    have build : ∀ n ≤ N, ∃ E : W ≃ₗ[ℝ] W,
        (∀ u, v' u = E (v u)) ∧ (∀ x, r' (E x) = r x) ∧
        (∀ i ≤ n, ∀ x, E x ∈ F i ↔ x ∈ F i) := by
      intro n
      induction n with
      | zero =>
        intro hn
        refine ⟨E0,hv0,hr0,?_⟩
        intro i hi x
        have hi0 : i=0 := by omega
        subst i
        rw [h0]
        simp
      | succ n ih =>
        intro hn
        obtain ⟨E,hv,hE,hpres⟩ := ih (by omega)
        let S := LinearMap.range v ⊔ F n
        let S' := LinearMap.range v' ⊔ F n
        let A := F (n+1)
        have hS (x : W) : E x ∈ S' ↔ x ∈ S := by
          constructor
          · intro hx
            obtain ⟨a,⟨u,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.1 hx
            have hb' : E.symm b ∈ F n := (hpres n le_rfl _).1
              (by rw [E.apply_symm_apply]; exact hb)
            have hx' : v u + E.symm b = x := by
              apply E.injective
              rw [map_add,← hv,E.apply_symm_apply,he]
            exact Submodule.mem_sup.2 ⟨v u,⟨u,rfl⟩,E.symm b,hb',hx'⟩
          · intro hx
            obtain ⟨a,⟨u,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.1 hx
            rw [← he,map_add,← hv]
            exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨u,rfl⟩)
              (Submodule.mem_sup_right ((hpres n le_rfl _).2 hb))
        have hA (x : W) (hx : x ∈ S) : E x ∈ A ↔ x ∈ A := by
          obtain ⟨a,⟨u,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.1 hx
          have hbA : b ∈ A := hmono (Nat.le_succ n) hb
          have hEbA : E b ∈ A := hmono (Nat.le_succ n) ((hpres n le_rfl _).2 hb)
          have hvA : v u ∈ A ↔ v' u ∈ A := by
            change u ∈ (F (n+1)).comap v ↔ u ∈ (F (n+1)).comap v'
            rw [(hflags (n+1) hn).1]
          rw [← he,map_add,← hv]
          constructor
          · intro hh
            have h1 : v' u ∈ A := by
              simpa using A.sub_mem hh hEbA
            exact A.add_mem (hvA.2 h1) hbA
          · intro hh
            have h1 : v u ∈ A := by
              simpa using A.sub_mem hh hbA
            exact A.add_mem (hvA.1 h1) hEbA
        let cA := restrictIntersection E S S' A hS hA
        have hRA : LinearMap.range (r.comp A.subtype) =
            LinearMap.range (r'.comp A.subtype) := by
          rw [range_restricted_reader,range_restricted_reader]
          exact (hflags (n+1) hn).2
        have hcA (x : S.comap A.subtype) :
            (r'.comp A.subtype) (cA x : A) = (r.comp A.subtype) (x : A) :=
          hE _
        obtain ⟨d,hdext,hd⟩ := extend_reader_equiv (r.comp A.subtype)
          (r'.comp A.subtype) (S.comap A.subtype) (S'.comap A.subtype) cA hRA hcA
        have hag (x : A) (hx : (x : W) ∈ S) : (d x : W) = E (x : W) :=
          congrArg Subtype.val (hdext ⟨x,hx⟩)
        obtain ⟨E',hExtS,hExtA,hE'⟩ := glue_flag_step r r' E S S' A hS hA hE hr d hd hag
        refine ⟨E',?_,hE',?_⟩
        · intro u
          rw [hExtS _ (Submodule.mem_sup_left ⟨u,rfl⟩),← hv]
        · intro i hi x
          by_cases hle : i ≤ n
          · constructor
            · intro hx
              let y := E.symm (E' x)
              have hy : y ∈ F i := (hpres i hle _).1
                (by rw [E.apply_symm_apply]; exact hx)
              have hyS : y ∈ S := Submodule.mem_sup_right (hmono hle hy)
              have hxy : y=x := E'.injective (by rw [hExtS y hyS,E.apply_symm_apply])
              rwa [← hxy]
            · intro hx
              rw [hExtS x (Submodule.mem_sup_right (hmono hle hx))]
              exact (hpres i hle _).2 hx
          · have hie : i=n+1 := by omega
            subst i
            constructor
            · intro hx
              let y : A := d.symm ⟨E' x,hx⟩
              have hy : E' (y : W) = E' x := by
                rw [hExtA,d.apply_symm_apply]
              have he : (y : W)=x := E'.injective hy
              rw [← he]; exact y.property
            · intro hx
              rw [show E' x = (d ⟨x,hx⟩ : W) from hExtA ⟨x,hx⟩]
              exact (d ⟨x,hx⟩).property
    exact build N le_rfl
  · rintro ⟨E,hv,hr,hF⟩
    refine ⟨?_,?_⟩
    · intro i hi
      have h := joint_reader_flags v v' r r' E (F i) hv hr (hF i hi)
      exact ⟨h.1,h.2.1⟩
    · ext u
      change r (v u) = r' (v' u)
      rw [hv,hr]

end
end LTIntRelease.LTInt.P03
