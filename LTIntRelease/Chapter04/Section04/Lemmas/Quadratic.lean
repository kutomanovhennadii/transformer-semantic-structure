/- Helper lemmas for item 3 of Theorem 390: the family of radicals of the combinations of the
forms is determined by the forms, its minimal members single out the summands, and the
uniqueness of two lines in the plane of one summand. -/
import LTIntRelease.Chapter04.Section04.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module
universe u

namespace Quad

/-! ### Covectors with prescribed values -/

section Witness

variable {B : Type u} [AddCommGroup B] [Module ℝ B]

theorem exists_witness {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (L : ι' → Dual ℝ B)
    (hL : LinearIndependent ℝ L) (x : ι' → ℝ) : ∃ u : B, ∀ i, L i u = x i := by
  let T : B →ₗ[ℝ] (ι' → ℝ) := LinearMap.pi L
  have hT : Function.Surjective T := by
    rw [← LinearMap.dualMap_injective_iff]
    refine (injective_iff_map_eq_zero _).2 fun ψ hψ => ?_
    have h1 : ∀ i, ψ (fun j => if i = j then 1 else 0) = 0 := by
      refine Fintype.linearIndependent_iff.1 hL (fun i => ψ (fun j => if i = j then 1 else 0)) ?_
      ext b
      have h2 := LinearMap.congr_fun hψ b
      rw [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ ψ (T b)] at h2
      simpa [T, LinearMap.sum_apply, mul_comm] using h2
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.pi_apply_eq_sum_univ ψ y]
    simp [h1]
  obtain ⟨u, hu⟩ := hT x
  exact ⟨u, fun i => congrFun hu i⟩

theorem exists_avoid {E : Type*} [AddCommGroup E] [Module ℝ E] {ι' : Type*} [Fintype ι']
    (f : ι' → Dual ℝ E) (hf : ∀ i, f i ≠ 0) : ∃ t : E, ∀ i, f i t ≠ 0 := by
  classical
  let s : Finset (Subspace ℝ E) := Finset.univ.image fun i => LinearMap.ker (f i)
  have htop : (⊤ : Subspace ℝ E) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    apply hf i
    ext x
    have : x ∈ LinearMap.ker (f i) := by rw [hi]; trivial
    simpa using this
  have h := Subspace.biUnion_ne_univ_of_top_nmem htop
  obtain ⟨t, ht⟩ := Set.ne_univ_iff_exists_not_mem _ |>.1 h
  refine ⟨t, fun i hi => ht ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨LinearMap.ker (f i), Finset.mem_image_of_mem _ (Finset.mem_univ i),
    LinearMap.mem_ker.2 hi⟩

end Witness

/-! ### Combinations of the forms -/

section Combination

/-- The functional `t ↦ ∑_l c_l t_l` of the combination coefficients. -/
def lam {s : ℕ} (c : Fin s → ℝ) : (Fin s → ℝ) →ₗ[ℝ] ℝ := ∑ l, c l • LinearMap.proj l

theorem lam_apply {s : ℕ} (c t : Fin s → ℝ) : lam c t = ∑ l, c l * t l := by
  simp [lam, LinearMap.sum_apply]

theorem lam_ne_zero {s : ℕ} {c : Fin s → ℝ} (hc : c ≠ 0) : lam c ≠ 0 := by
  intro h
  apply hc
  funext l
  have := LinearMap.congr_fun h (Pi.single l 1)
  simpa [lam_apply, Pi.single_apply] using this

theorem exists_smul_of_ker_le {s : ℕ} {c c' : Fin s → ℝ}
    (hker : LinearMap.ker (lam c) ≤ LinearMap.ker (lam c')) : ∃ a : ℝ, c' = a • c := by
  have h := mem_span_of_iInf_ker_le_ker (ι := Unit) (L := fun _ => lam c) (K := lam c')
    (by simpa using hker)
  rw [Set.range_const, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, funext fun l => ?_⟩
  have := LinearMap.congr_fun ha (Pi.single l 1)
  simpa [lam_apply, Pi.single_apply] using this.symm

variable {B : Type u} [AddCommGroup B] [Module ℝ B] {s : ℕ}

/-- The combination `∑_l t_l q_l` of the forms. -/
def ft (D : QuadDecomp B s) (t : Fin s → ℝ) (v : B) : ℝ := ∑ l, t l * D.form l v

theorem ft_eq (D : QuadDecomp B s) (t : Fin s → ℝ) (v : B) :
    ft D t v = ∑ j, lam (D.c j) t * (D.α j v * D.β j v) := by
  simp only [ft, QuadDecomp.form, lam_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The vectors `u` with `q(u + v) = q(u) + q(v)` for all `v`: the radical of a quadratic form. -/
def radSet (f : B → ℝ) : Set B := {u | ∀ v, f (u + v) = f u + f v}

/-- The vectors on which the covectors of the summands in `Z` vanish. -/
def Kset (D : QuadDecomp B s) (Z : Set (Fin D.r)) : Set B :=
  {u | ∀ j ∈ Z, D.α j u = 0 ∧ D.β j u = 0}

theorem radSet_ft (D : QuadDecomp B s) (t : Fin s → ℝ) :
    radSet (ft D t) = Kset D {j | lam (D.c j) t ≠ 0} := by
  ext u
  constructor
  · intro hu j hj
    have key : ∀ v, ∑ i, lam (D.c i) t * (D.α i u * D.β i v + D.β i u * D.α i v) = 0 := by
      intro v
      have h := hu v
      simp only [ft_eq, map_add] at h
      have h2 : ∑ i, lam (D.c i) t * (D.α i u * D.β i v + D.β i u * D.α i v) =
          ∑ i, lam (D.c i) t * ((D.α i u + D.α i v) * (D.β i u + D.β i v)) -
            (∑ i, lam (D.c i) t * (D.α i u * D.β i u) +
              ∑ i, lam (D.c i) t * (D.α i v * D.β i v)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h2, h, sub_self]
    have hzero : ∑ i : Fin D.r ⊕ Fin D.r,
        (Sum.elim (fun i => lam (D.c i) t * D.β i u) (fun i => lam (D.c i) t * D.α i u) i) •
          Sum.elim D.α D.β i = 0 := by
      ext v
      rw [Fintype.sum_sum_type]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Sum.elim_inl,
        Sum.elim_inr, smul_eq_mul, LinearMap.zero_apply]
      refine Eq.trans ?_ (key v)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have := Fintype.linearIndependent_iff.1 D.lin_indep _ hzero
    have h1 := this (Sum.inl j)
    have h2 := this (Sum.inr j)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    exact ⟨(mul_eq_zero.1 h2).resolve_left hj, (mul_eq_zero.1 h1).resolve_left hj⟩
  · intro hu v
    simp only [ft_eq, map_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : lam (D.c i) t = 0
    · simp [hi]
    · obtain ⟨h1, h2⟩ := hu i hi
      rw [h1, h2]
      ring

end Combination

/-! ### The family of radicals and its minimal members -/

section Family

variable {B : Type u} [AddCommGroup B] [Module ℝ B] {s : ℕ}

/-- The family of the radicals of the combinations of the forms. -/
def Fam (D : QuadDecomp B s) : Set (Set B) := {S | ∃ t, S = radSet (ft D t)}

theorem Fam_eq {D D' : QuadDecomp B s} (h : ∀ l v, D.form l v = D'.form l v) :
    Fam D = Fam D' := by
  have : ∀ t, ft D t = ft D' t := fun t => funext fun v => by simp [ft, h]
  simp only [Fam, this]

theorem mem_Fam (D : QuadDecomp B s) (S : Set B) :
    S ∈ Fam D ↔ ∃ t, S = Kset D {j | lam (D.c j) t ≠ 0} := by
  simp only [Fam, Set.mem_setOf_eq, radSet_ft]

theorem Kset_anti (D : QuadDecomp B s) {Z Z' : Set (Fin D.r)} (h : Z ⊆ Z') :
    Kset D Z' ⊆ Kset D Z := fun _ hu j hj => hu j (h hj)

theorem witness_vals (D : QuadDecomp B s) (x : Fin D.r ⊕ Fin D.r → ℝ) :
    ∃ u : B, ∀ i, Sum.elim D.α D.β i u = x i := by
  classical
  exact exists_witness _ D.lin_indep x

/-- A vector on which the covector `α_j` is `1` and all the other covectors vanish. -/
theorem unit_mem (D : QuadDecomp B s) (j : Fin D.r) :
    ∃ u : B, u ∈ Kset D {k | k ≠ j} ∧ D.α j u = 1 := by
  classical
  obtain ⟨u, hu⟩ := witness_vals D (Pi.single (Sum.inl j) 1)
  refine ⟨u, fun k hk => ⟨?_, ?_⟩, by simpa using hu (Sum.inl j)⟩
  · have hk' : k ≠ j := hk
    simpa [Pi.single_apply, hk'] using hu (Sum.inl k)
  · simpa [Pi.single_apply] using hu (Sum.inr k)

theorem Kset_ne_of_ne (D : QuadDecomp B s) {j j' : Fin D.r}
    (h : Kset D {k | k ≠ j'} ⊆ Kset D {k | k ≠ j}) : j' = j := by
  by_contra hne
  obtain ⟨u, hu, h1⟩ := unit_mem D j'
  have := (h hu) j' hne
  rw [this.1] at h1
  exact zero_ne_one h1

theorem Kset_ne_univ (D : QuadDecomp B s) (j : Fin D.r) :
    Kset D {k | k ≠ j} ≠ Kset D Set.univ := by
  intro h
  obtain ⟨u, hu, h1⟩ := unit_mem D j
  rw [h] at hu
  rw [(hu j (Set.mem_univ j)).1] at h1
  exact zero_ne_one h1

theorem exists_all (D : QuadDecomp B s) : ∃ t, ∀ j, lam (D.c j) t ≠ 0 :=
  exists_avoid (fun j => lam (D.c j)) (fun j => lam_ne_zero (D.profile_ne_zero j))

theorem exists_but_one (D : QuadDecomp B s) (j : Fin D.r) :
    ∃ t, lam (D.c j) t = 0 ∧ ∀ k, k ≠ j → lam (D.c k) t ≠ 0 := by
  let E := LinearMap.ker (lam (D.c j))
  have hf : ∀ k : {k : Fin D.r // k ≠ j}, (lam (D.c k.1)).comp E.subtype ≠ 0 := by
    intro k hk
    have hker : LinearMap.ker (lam (D.c j)) ≤ LinearMap.ker (lam (D.c k.1)) := by
      intro x hx
      have := LinearMap.congr_fun hk ⟨x, hx⟩
      simpa using this
    obtain ⟨a, ha⟩ := exists_smul_of_ker_le hker
    exact D.profile_not_prop k.1 j k.2 a ha
  obtain ⟨t, ht⟩ := exists_avoid
    (fun k : {k : Fin D.r // k ≠ j} => (lam (D.c k.1)).comp E.subtype) hf
  refine ⟨t.1, t.2, fun k hk => ?_⟩
  simpa using ht ⟨k, hk⟩

theorem Kset_univ_mem (D : QuadDecomp B s) : Kset D Set.univ ∈ Fam D := by
  obtain ⟨t, ht⟩ := exists_all D
  refine (mem_Fam D _).2 ⟨t, ?_⟩
  have : {j | lam (D.c j) t ≠ 0} = Set.univ := Set.eq_univ_of_forall ht
  rw [this]

theorem Kset_but_mem (D : QuadDecomp B s) (j : Fin D.r) : Kset D {k | k ≠ j} ∈ Fam D := by
  obtain ⟨t, h0, ht⟩ := exists_but_one D j
  refine (mem_Fam D _).2 ⟨t, ?_⟩
  have : {k | lam (D.c k) t ≠ 0} = {k | k ≠ j} := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [h0]
    · simp [hk, ht k hk]
  rw [this]

theorem Kset_but_le (D : QuadDecomp B s) (t : Fin s → ℝ) {j : Fin D.r} (hj : lam (D.c j) t = 0) :
    Kset D {k | k ≠ j} ⊆ Kset D {k | lam (D.c k) t ≠ 0} :=
  Kset_anti D fun k hk hkj => hk (by rw [hkj]; exact hj)

theorem exists_zero_of_ne (D : QuadDecomp B s) (t : Fin s → ℝ)
    (h : Kset D {k | lam (D.c k) t ≠ 0} ≠ Kset D Set.univ) : ∃ j, lam (D.c j) t = 0 := by
  by_contra hcon
  push_neg at hcon
  apply h
  have : {j | lam (D.c j) t ≠ 0} = Set.univ := Set.eq_univ_of_forall hcon
  rw [this]

/-- The minimal members of the family of radicals, other than the least one, are exactly the
sets `Kset D {k | k ≠ j}`. -/
theorem minl_iff (D : QuadDecomp B s) (S : Set B) :
    (S ∈ Fam D ∧ S ≠ Kset D Set.univ ∧
      ∀ S' ∈ Fam D, S' ≠ Kset D Set.univ → S' ⊆ S → S' = S) ↔
      ∃ j, S = Kset D {k | k ≠ j} := by
  constructor
  · rintro ⟨hS, hne, hmin⟩
    obtain ⟨t, rfl⟩ := (mem_Fam D S).1 hS
    obtain ⟨j, hj⟩ := exists_zero_of_ne D t hne
    exact ⟨j, (hmin _ (Kset_but_mem D j) (Kset_ne_univ D j) (Kset_but_le D t hj)).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Kset_but_mem D j, Kset_ne_univ D j, fun S' hS' hne' hsub => ?_⟩
    obtain ⟨t, rfl⟩ := (mem_Fam D S').1 hS'
    obtain ⟨j', hj'⟩ := exists_zero_of_ne D t hne'
    have hle := Kset_but_le D t hj'
    have := Kset_ne_of_ne D (hle.trans hsub)
    subst this
    exact Set.Subset.antisymm hsub hle

theorem Kset_univ_eq {D D' : QuadDecomp B s} (h : ∀ l v, D.form l v = D'.form l v) :
    Kset D Set.univ = Kset D' Set.univ := by
  have hF := Fam_eq h
  have h1 : ∀ S ∈ Fam D, Kset D Set.univ ⊆ S := fun S hS => by
    obtain ⟨t, rfl⟩ := (mem_Fam D S).1 hS
    exact Kset_anti D (Set.subset_univ _)
  have h2 : ∀ S ∈ Fam D', Kset D' Set.univ ⊆ S := fun S hS => by
    obtain ⟨t, rfl⟩ := (mem_Fam D' S).1 hS
    exact Kset_anti D' (Set.subset_univ _)
  exact Set.Subset.antisymm (h1 _ (by rw [hF]; exact Kset_univ_mem D'))
    (h2 _ (by rw [← hF]; exact Kset_univ_mem D))

theorem exists_perm (D D' : QuadDecomp B s) (h : ∀ l v, D.form l v = D'.form l v) :
    ∃ σ : Fin D.r ≃ Fin D'.r, ∀ j, Kset D {k | k ≠ j} = Kset D' {k | k ≠ σ j} := by
  have hF := Fam_eq h
  have hN := Kset_univ_eq h
  have hfwd : ∀ j, ∃ k, Kset D {k | k ≠ j} = Kset D' {k' | k' ≠ k} := fun j => by
    have := (minl_iff D (Kset D {k | k ≠ j})).2 ⟨j, rfl⟩
    rw [hF, hN] at this
    exact (minl_iff D' _).1 this
  have hbwd : ∀ k, ∃ j, Kset D' {k' | k' ≠ k} = Kset D {k | k ≠ j} := fun k => by
    have := (minl_iff D' (Kset D' {k' | k' ≠ k})).2 ⟨k, rfl⟩
    rw [← hF, ← hN] at this
    exact (minl_iff D _).1 this
  choose f hf using hfwd
  have hinj : Function.Injective f := by
    intro j j' hjj
    have : Kset D {k | k ≠ j} = Kset D {k | k ≠ j'} := by rw [hf j, hf j', hjj]
    exact (Kset_ne_of_ne D this.symm.subset).symm
  have hsurj : Function.Surjective f := by
    intro k
    obtain ⟨j, hj⟩ := hbwd k
    refine ⟨j, ?_⟩
    have : Kset D' {k' | k' ≠ f j} = Kset D' {k' | k' ≠ k} := by rw [← hf j, hj]
    exact Kset_ne_of_ne D' this.subset
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j => hf j⟩

/-- A covector that vanishes on the common kernel and on the sets `Kset D {k | k ≠ j}`, `j ≠ m`,
lies in the plane of the summand `m`. -/
theorem cov_mem (D : QuadDecomp B s) (m : Fin D.r) (φ : Dual ℝ B)
    (hN : ∀ u ∈ Kset D Set.univ, φ u = 0)
    (hK : ∀ j, j ≠ m → ∀ u ∈ Kset D {k | k ≠ j}, φ u = 0) :
    ∃ a b : ℝ, φ = a • D.α m + b • D.β m := by
  classical
  have hspan : φ ∈ Submodule.span ℝ (Set.range (Sum.elim D.α D.β)) := by
    refine mem_span_of_iInf_ker_le_ker ?_
    intro u hu
    rw [Submodule.mem_iInf] at hu
    refine LinearMap.mem_ker.2 (hN u fun j _ => ⟨?_, ?_⟩)
    · exact LinearMap.mem_ker.1 (hu (Sum.inl j))
    · exact LinearMap.mem_ker.1 (hu (Sum.inr j))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  have hcoef : ∀ (i : Fin D.r ⊕ Fin D.r) (j : Fin D.r), j ≠ m →
      (i = Sum.inl j ∨ i = Sum.inr j) → c i = 0 := by
    intro i j hjm hi
    obtain ⟨u, hu⟩ := witness_vals D (Pi.single i 1)
    have hmem : u ∈ Kset D {k | k ≠ j} := by
      intro k hk
      have hk' : k ≠ j := hk
      constructor
      · have := hu (Sum.inl k)
        rcases hi with rfl | rfl <;> simpa [Pi.single_apply, hk'] using this
      · have := hu (Sum.inr k)
        rcases hi with rfl | rfl <;> simpa [Pi.single_apply, hk'] using this
    have h1 := hK j hjm u hmem
    rw [← hc] at h1
    have hsum : (∑ k, c k • Sum.elim D.α D.β k) u = c i := by
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul, hu, Pi.single_apply]
      simp
    exact hsum.symm.trans h1
  refine ⟨c (Sum.inl m), c (Sum.inr m), ?_⟩
  rw [← hc, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single m
      (fun j _ hj => by rw [hcoef (Sum.inl j) j hj (Or.inl rfl), zero_smul])
      (fun h => absurd (Finset.mem_univ m) h),
    Finset.sum_eq_single m
      (fun j _ hj => by rw [hcoef (Sum.inr j) j hj (Or.inr rfl), zero_smul])
      (fun h => absurd (Finset.mem_univ m) h)]

end Family

/-! ### Item 3 of Theorem 390 -/

/-- Item 3 of Theorem 390. -/
theorem quad_unique {B : Type u} [AddCommGroup B] [Module ℝ B] {s : ℕ}
    (D D' : QuadDecomp B s) (h : ∀ l v, D.form l v = D'.form l v) :
    ∃ σ : Fin D.r ≃ Fin D'.r, ∀ j, D.pair j = D'.pair (σ j) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ D'.c (σ j) = κ • D.c j := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm D D' h
  have hN := Kset_univ_eq h
  -- the covectors of the summand `σ m` of `D'` lie in the plane of the summand `m` of `D`
  have hcov : ∀ (φ : Dual ℝ B) (m : Fin D.r), (∀ u ∈ Kset D' Set.univ, φ u = 0) →
      (∀ j, j ≠ m → ∀ u ∈ Kset D' {k | k ≠ σ j}, φ u = 0) →
      ∃ a b : ℝ, φ = a • D.α m + b • D.β m := by
    intro φ m h1 h2
    refine cov_mem D m φ (fun u hu => h1 u (by rw [← hN]; exact hu)) fun j hj u hu => ?_
    exact h2 j hj u (by rw [← hσ j]; exact hu)
  have cov' : ∀ m : Fin D.r, (∃ a b : ℝ, D'.α (σ m) = a • D.α m + b • D.β m) ∧
      ∃ a b : ℝ, D'.β (σ m) = a • D.α m + b • D.β m := by
    intro m
    refine ⟨hcov _ m (fun u hu => (hu (σ m) (Set.mem_univ _)).1) fun j hj u hu =>
      (hu (σ m) fun e => hj (σ.injective e).symm).1, hcov _ m (fun u hu => (hu (σ m)
        (Set.mem_univ _)).2) fun j hj u hu => (hu (σ m) fun e => hj (σ.injective e).symm).2⟩
  -- vectors with prescribed values of the two covectors of the summand `j`
  have hev : ∀ (j : Fin D.r) (x y : ℝ), ∃ u : B, D.α j u = x ∧ D.β j u = y ∧
      ∀ m, m ≠ j → D.α m u = 0 ∧ D.β m u = 0 := by
    intro j x y
    obtain ⟨u, hu⟩ := witness_vals D
      (Sum.elim (fun m => if m = j then x else 0) (fun m => if m = j then y else 0))
    refine ⟨u, by simpa using hu (Sum.inl j), by simpa using hu (Sum.inr j), fun m hm => ⟨?_, ?_⟩⟩
    · simpa [hm] using hu (Sum.inl m)
    · simpa [hm] using hu (Sum.inr m)
  refine ⟨σ, fun j => ?_⟩
  obtain ⟨a, b, hα⟩ := (cov' j).1
  obtain ⟨a', b', hβ⟩ := (cov' j).2
  have hid : ∀ (l : Fin s) (x y : ℝ), D.c j l * (x * y) =
      D'.c (σ j) l * ((a * x + b * y) * (a' * x + b' * y)) := by
    intro l x y
    obtain ⟨u, hx, hy, hz⟩ := hev j x y
    have e1 : D.form l u = D.c j l * (x * y) := by
      unfold QuadDecomp.form
      rw [Finset.sum_eq_single j]
      · rw [hx, hy]
      · intro m _ hm
        rw [(hz m hm).1, zero_mul, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have e2 : D'.form l u = D'.c (σ j) l * ((a * x + b * y) * (a' * x + b' * y)) := by
      unfold QuadDecomp.form
      rw [Finset.sum_eq_single (σ j)]
      · rw [hα, hβ]
        simp [hx, hy]
      · intro k' _ hk'
        obtain ⟨m, rfl⟩ := σ.surjective k'
        have hm : m ≠ j := fun e => hk' (by rw [e])
        obtain ⟨a1, b1, h1⟩ := (cov' m).1
        rw [h1]
        simp [(hz m hm).1, (hz m hm).2]
      · intro hj
        exact absurd (Finset.mem_univ _) hj
    rw [← e1, ← e2]
    exact h l u
  obtain ⟨l0, hl0⟩ : ∃ l, D.c j l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact D.profile_ne_zero j (funext hcon)
  have h10 : D'.c (σ j) l0 * (a * a') = 0 := by linear_combination -(hid l0 1 0)
  have h01 : D'.c (σ j) l0 * (b * b') = 0 := by linear_combination -(hid l0 0 1)
  have h11 : D.c j l0 = D'.c (σ j) l0 * ((a + b) * (a' + b')) := by
    linear_combination hid l0 1 1
  have hc' : D'.c (σ j) l0 ≠ 0 := fun h0 => hl0 (by rw [h11, h0, zero_mul])
  have haa : a * a' = 0 := (mul_eq_zero.1 h10).resolve_left hc'
  have hbb : b * b' = 0 := (mul_eq_zero.1 h01).resolve_left hc'
  have hμ : (a + b) * (a' + b') ≠ 0 := fun h0 => hl0 (by rw [h11, h0, mul_zero])
  have hα0 : D'.α (σ j) ≠ 0 := by simpa using D'.lin_indep.ne_zero (Sum.inl (σ j))
  have hβ0 : D'.β (σ j) ≠ 0 := by simpa using D'.lin_indep.ne_zero (Sum.inr (σ j))
  refine ⟨?_, ((a + b) * (a' + b'))⁻¹, inv_ne_zero hμ, funext fun l => ?_⟩
  · -- the pair of lines
    rcases mul_eq_zero.1 haa with ha0 | ha0
    · -- `a = 0`: then `α' ∥ β_j` and `β' ∥ α_j`
      have hb0 : b ≠ 0 := fun hb => hα0 (by rw [hα, ha0, hb]; simp)
      have hb'0 : b' = 0 := (mul_eq_zero.1 hbb).resolve_left hb0
      have ha'0 : a' ≠ 0 := fun ha' => hβ0 (by rw [hβ, ha', hb'0]; simp)
      have e1 : Submodule.span ℝ {D'.α (σ j)} = Submodule.span ℝ {D.β j} := by
        rw [hα, ha0]
        simpa using Submodule.span_singleton_smul_eq (IsUnit.mk0 b hb0) (D.β j)
      have e2 : Submodule.span ℝ {D'.β (σ j)} = Submodule.span ℝ {D.α j} := by
        rw [hβ, hb'0]
        simpa using Submodule.span_singleton_smul_eq (IsUnit.mk0 a' ha'0) (D.α j)
      unfold QuadDecomp.pair
      rw [e1, e2]
      exact Set.pair_comm _ _
    · -- `a' = 0`: then `α' ∥ α_j` and `β' ∥ β_j`
      have hb'0 : b' ≠ 0 := fun hb => hβ0 (by rw [hβ, ha0, hb]; simp)
      have hb0 : b = 0 := (mul_eq_zero.1 hbb).resolve_right hb'0
      have ha0' : a ≠ 0 := fun ha => hα0 (by rw [hα, ha, hb0]; simp)
      have e1 : Submodule.span ℝ {D'.α (σ j)} = Submodule.span ℝ {D.α j} := by
        rw [hα, hb0]
        simpa using Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha0') (D.α j)
      have e2 : Submodule.span ℝ {D'.β (σ j)} = Submodule.span ℝ {D.β j} := by
        rw [hβ, ha0]
        simpa using Submodule.span_singleton_smul_eq (IsUnit.mk0 b' hb'0) (D.β j)
      unfold QuadDecomp.pair
      rw [e1, e2]
  · -- the profiles
    have h1 : D.c j l = D'.c (σ j) l * ((a + b) * (a' + b')) := by
      linear_combination hid l 1 1
    show D'.c (σ j) l = ((a + b) * (a' + b'))⁻¹ * D.c j l
    rw [h1, mul_comm (D'.c (σ j) l), ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

end Quad

end
end LTIntRelease.LTInt.Ch4
