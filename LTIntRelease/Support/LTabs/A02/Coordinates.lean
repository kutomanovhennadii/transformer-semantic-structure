/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Definition 22, Definition 24, Definition 34. -/
import LTIntRelease.Support.LTabs.A01
namespace LTIntRelease.LTabs.A02
open Set Function
open LTIntRelease.LTabs.A01
open scoped BigOperators
noncomputable section

section Equiv
variable {X X' Y Y' X'' Y'' : Type*}

/- Paper: Definition 22 "Consistent change of internal coordinates" (Section 1.3). -/
def changeStep (c : X ≃ X') (d : Y ≃ Y') (f : X → Y) : X' → Y' :=
  fun x => d (f (c.symm x))

/- Paper: Definition 22 "Consistent change of internal coordinates" (Section 1.3). -/
def changeDomain (c : X ≃ X') (U : Set X) : Set X' := c.symm ⁻¹' U

@[simp] theorem changeStep_apply (c : X ≃ X') (d : Y ≃ Y') (f : X → Y) (x : X) :
    changeStep c d f (c x) = d (f x) := by simp [changeStep]

@[simp] theorem changeDomain_iff (c : X ≃ X') (U : Set X) (x : X) :
    c x ∈ changeDomain c U ↔ x ∈ U := by simp [changeDomain]

theorem changeStep_unique (c : X ≃ X') (d : Y ≃ Y') (f : X → Y)
    (g : X' → Y') (U : Set X) (h : ∀ x ∈ U, g (c x) = d (f x)) :
    Set.EqOn g (changeStep c d f) (changeDomain c U) := by
  intro y hy
  have hh := h (c.symm y) hy
  simpa [changeStep] using hh

/- Paper: Definition 22 "Consistent change of internal coordinates" (Section 1.3). -/
theorem changeDomain_image (c : X ≃ X') (U : Set X) :
    changeDomain c U = c '' U := by
  ext y
  constructor
  · intro hy
    exact ⟨c.symm y, hy, c.apply_symm_apply y⟩
  · rintro ⟨x,hx,rfl⟩
    exact (changeDomain_iff c U x).2 hx

theorem changeStep_trans (c : X ≃ X') (d : Y ≃ Y')
    (a : X' ≃ X'') (b : Y' ≃ Y'') (f : X → Y) :
    changeStep a b (changeStep c d f) = changeStep (c.trans a) (d.trans b) f := by
  rfl

theorem changeStep_symm (c : X ≃ X') (d : Y ≃ Y') (f : X → Y) :
    changeStep c.symm d.symm (changeStep c d f) = f := by
  funext x
  simp [changeStep]
end Equiv

section Causal
variable {n : ℕ} {E F G H : Fin n → Type*}

/- Paper: Definition 24 "Two-sided causal change of coordinates" (Section 1.3);
   Definition 34 "Three kinds of agreement of computations" (Section 1.3). -/
def BiCausal (c : State E ≃ State F) : Prop :=
  CausalBridgeOn Set.univ c ∧ CausalBridgeOn Set.univ c.symm

theorem bicausal_symm (c : State E ≃ State F) (h : BiCausal c) : BiCausal c.symm :=
  ⟨h.2,h.1⟩

theorem bicausal_refl : BiCausal (Equiv.refl (State E)) := by
  constructor <;> intro x y hx hy i he <;> exact he i le_rfl

theorem bicausal_trans (c : State E ≃ State F) (d : State F ≃ State G)
    (hc : BiCausal c) (hd : BiCausal d) : BiCausal (c.trans d) := by
  constructor
  · intro x y hx hy i he
    apply hd.1 (c x) (c y) (Set.mem_univ _) (Set.mem_univ _) i
    intro j hj
    exact hc.1 x y hx hy j (fun k hk => he k (hk.trans hj))
  · intro x y hx hy i he
    apply hc.2 (d.symm x) (d.symm y) (Set.mem_univ _) (Set.mem_univ _) i
    intro j hj
    exact hd.2 x y hx hy j (fun k hk => he k (hk.trans hj))

theorem causal_changeStep (c : State E ≃ State F) (d : State G ≃ State H)
    (hc : BiCausal c) (hd : BiCausal d) (f : State E → State G) (U : Set (State E))
    (hf : CausalBridgeOn U f) :
    CausalBridgeOn (changeDomain c U) (changeStep c d f) := by
  intro x y hx hy i he
  apply hd.1 (f (c.symm x)) (f (c.symm y)) (Set.mem_univ _) (Set.mem_univ _) i
  intro j hj
  apply hf (c.symm x) (c.symm y) hx hy j
  intro k hk
  exact hc.2 x y (Set.mem_univ _) (Set.mem_univ _) k
    (fun a ha => he a (ha.trans (hk.trans hj)))
end Causal

section Prefix
variable {E F G H : ℕ → Type*}

/- Paper: Definition 24 "Two-sided causal change of coordinates" (Section 1.3). -/
def PrefixCompatible (cap : ℕ) (c : ∀ n, FamilyState E n ≃ FamilyState F n) : Prop :=
  ∀ m n, 0 < m → ∀ h : m ≤ n, n ≤ cap → ∀ x,
    restrictPrefix h (c n x) = c m (restrictPrefix h x)

theorem prefix_compatible_symm (cap : ℕ) (c : ∀ n, FamilyState E n ≃ FamilyState F n)
    (hc : PrefixCompatible cap c) :
    PrefixCompatible cap (fun n => (c n).symm) := by
  intro m n hm h hn x
  apply (c m).injective
  have hh := hc m n hm h hn ((c n).symm x)
  simpa using hh.symm

theorem prefix_compatible_refl (cap : ℕ) :
    PrefixCompatible (E:=E) (F:=E) cap (fun n => Equiv.refl _) := by
  intro m n hm h hn x
  rfl

theorem prefix_compatible_trans (cap : ℕ)
    (c : ∀ n, FamilyState E n ≃ FamilyState F n)
    (d : ∀ n, FamilyState F n ≃ FamilyState G n)
    (hc : PrefixCompatible cap c) (hd : PrefixCompatible cap d) :
    PrefixCompatible cap (fun n => (c n).trans (d n)) := by
  intro m n hm h hn x
  change restrictPrefix h (d n (c n x)) = d m (c m (restrictPrefix h x))
  rw [hd m n hm h hn, hc m n hm h hn]

theorem consistent_changeStep {Θ : Type*} (cap : ℕ)
    (c : ∀ n, FamilyState E n ≃ FamilyState F n)
    (d : ∀ n, FamilyState G n ≃ FamilyState H n)
    (hc : PrefixCompatible cap c) (hd : PrefixCompatible cap d)
    (U : ∀ n, Set (FamilyState E n × Θ))
    (f : ∀ n, FamilyState E n × Θ → FamilyState G n)
    (hf : PrefixConsistentOn cap U f) :
    PrefixConsistentOn cap (fun n => (fun z => ((c n).symm z.1,z.2)) ⁻¹' U n)
      (fun n z => d n (f n ((c n).symm z.1,z.2))) := by
  intro m n hm h hn z hz
  have hh := hf m n hm h hn ((c n).symm z.1,z.2) hz
  have hi := prefix_compatible_symm cap c hc m n hm h hn z.1
  constructor
  · change ((c m).symm (restrictPrefix h z.1),z.2) ∈ U m
    rw [← hi]
    exact hh.1
  · change restrictPrefix h (d n (f n ((c n).symm z.1,z.2))) =
      d m (f m ((c m).symm (restrictPrefix h z.1),z.2))
    rw [hd m n hm h hn, hh.2, hi]
end Prefix

section Run
variable {X Y : ℕ → Type*}
theorem changeRun (c : ∀ l, X l ≃ Y l) (f : ∀ l, X l → X (l+1))
    (x : X 0) (L : ℕ) :
    simpleRun (fun l => changeStep (c l) (c (l+1)) (f l)) L (c 0 x) =
      c L (simpleRun f L x) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    simp only [simpleRun,ih,changeStep_apply]

def runAdmissible (f : ∀ l, X l → X (l+1)) (U : ∀ l, Set (X l)) (x : X 0)
    (L : ℕ) : Prop := ∀ l < L, simpleRun f l x ∈ U l

theorem changeRunDomain (c : ∀ l, X l ≃ Y l) (f : ∀ l, X l → X (l+1))
    (U : ∀ l, Set (X l)) (x : X 0) (L : ℕ) :
    runAdmissible (fun l => changeStep (c l) (c (l+1)) (f l))
      (fun l => changeDomain (c l) (U l)) (c 0 x) L ↔ runAdmissible f U x L := by
  simp only [runAdmissible,changeRun,changeDomain_iff]
end Run

section Linear
variable {X X' Y Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

def linChange (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (f : X → Y) : X' → Y' :=
  fun y => d (f (c.symm y))

@[simp] theorem linChange_apply (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (f : X → Y) (x : X) :
    linChange c d f (c x) = d (f x) := by simp [linChange]

theorem isOpen_changeDomain (c : X ≃L[ℝ] X') (U : Set X) (ho : IsOpen U) :
    IsOpen (c.symm ⁻¹' U) := ho.preimage c.symm.continuous

theorem contDiff_changeStep (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (f : X → Y)
    (U : Set X) (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (linChange c d f) (c.symm ⁻¹' U) := by
  exact (d.comp_contDiffOn_iff).2
    ((c.symm.contDiffOn_comp_iff).2 hf)
end Linear

section Blocks
variable {n : ℕ} {E F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

theorem causal_iff_zero_blocks (T : State E →L[ℝ] State F) :
    CausalBridgeOn Set.univ T ↔ ∀ i j, i < j → block T i j = 0 := by
  constructor
  · intro hc i j hij
    ext v
    change T (injectCoord j v) i = 0
    have he : ∀ k ≤ i, (injectCoord j v) k = (0 : State E) k := by
      intro k hk
      have hkj : k ≠ j := ne_of_lt (lt_of_le_of_lt hk hij)
      simpa [coord] using coord_inject_other k j hkj v
    simpa using hc (injectCoord j v) 0 (Set.mem_univ _) (Set.mem_univ _) i he
  · intro hz x y hx hy i he
    rw [block_apply_sum T,block_apply_sum T]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j ≤ i
    · rw [he j hji]
    · rw [hz i j (lt_of_not_ge hji)]
      simp


-- Induction over the finite position order; the diagonal contribution is
-- the only remaining term once earlier coordinates agree.
theorem triangular_inverse_of_diag (c : State E ≃L[ℝ] State F)
    (hc : CausalBridgeOn Set.univ c)
    (hd : ∀ i, Function.Injective (block (c : State E →L[ℝ] State F) i i)) :
    CausalBridgeOn Set.univ c.symm := by
  classical
  intro x y hx hy i hp
  let T : State E →L[ℝ] State F := c
  let z : State E := c.symm x-c.symm y
  have hT : T z = x-y := by simp [T,z,map_sub]
  have hz : ∀ k : Fin n, k ≤ i → z k = 0 := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro hki
      have hv : T z k = 0 := by rw [hT]; exact sub_eq_zero.mpr (hp k hki)
      have hsum : (∑ j : Fin n, block T k j (z j)) = block T k k (z k) := by
        apply Finset.sum_eq_single k
        · intro j hj hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih j hlt (le_trans hlt.le hki),map_zero]
          · rw [(causal_iff_zero_blocks T).1 hc k j hgt]
            simp
        · simp
      rw [block_apply_sum T,hsum] at hv
      exact hd k (by simpa using hv)
  exact sub_eq_zero.mp (hz i le_rfl)

-- Prefix spaces are dependent products indexed by the actual initial segment.
abbrev Cut (E : Fin n → Type*) (k : Fin n) := (j : {j : Fin n // j ≤ k}) → E j.val

def cutRestrict (k : Fin n) (x : State E) : Cut E k := fun j => x j.val

def cutExtend (k : Fin n) (u : Cut E k) : State E :=
  fun j => if h : j ≤ k then u ⟨j,h⟩ else 0

@[simp] theorem cutExtend_restrict_at (k : Fin n) (u : Cut E k) (j : {j : Fin n // j ≤ k}) :
    cutExtend k u j.val = u j := by simp [cutExtend,j.property]

def cutMap (T : State E →L[ℝ] State F) (k : Fin n) : Cut E k →ₗ[ℝ] Cut F k where
  toFun u := cutRestrict k (T (cutExtend k u))
  map_add' u v := by
    have h : cutExtend k (u+v) = cutExtend k u + cutExtend k v := by
      funext j
      by_cases hj : j ≤ k <;> simp [cutExtend,hj]
    funext j
    simp [h,cutRestrict,map_add]
  map_smul' a u := by
    have h : cutExtend k (a • u) = a • cutExtend k u := by
      funext j
      by_cases hj : j ≤ k <;> simp [cutExtend,hj]
    funext j
    simp [h,cutRestrict,map_smul]

theorem cutMap_commute (T : State E →L[ℝ] State F)
    (hc : CausalBridgeOn Set.univ T) (k : Fin n) (x : State E) :
    cutMap T k (cutRestrict k x) = cutRestrict k (T x) := by
  funext j
  apply hc (cutExtend k (cutRestrict k x)) x (Set.mem_univ _) (Set.mem_univ _) j.val
  intro a ha
  simp [cutExtend,cutRestrict,le_trans ha j.property]

theorem cutMap_surjective (c : State E ≃L[ℝ] State F)
    (hc : CausalBridgeOn Set.univ c) (k : Fin n) :
    Function.Surjective (cutMap (c : State E →L[ℝ] State F) k) := by
  intro u
  refine ⟨cutRestrict k (c.symm (cutExtend k u)),?_⟩
  rw [cutMap_commute _ hc]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  funext j
  exact cutExtend_restrict_at k u j

theorem equal_dim_causal_inverse (c : State E ≃L[ℝ] State F)
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
    (hc : CausalBridgeOn Set.univ c)
    (hd : ∀ i, Module.finrank ℝ (E i) = Module.finrank ℝ (F i)) :
    CausalBridgeOn Set.univ c.symm := by
  intro x y hx hy i hp
  have he : Module.finrank ℝ (Cut E i) = Module.finrank ℝ (Cut F i) := by
    rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro j hj
    exact hd j.val
  have hinj : Function.Injective (cutMap (c : State E →L[ℝ] State F) i) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).2 (cutMap_surjective c hc i)
  have hcut : cutRestrict i (c.symm x) = cutRestrict i (c.symm y) := by
    apply hinj
    rw [cutMap_commute _ hc,cutMap_commute _ hc]
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
    funext j
    exact hp j.val j.property
  exact congrFun hcut ⟨i,le_rfl⟩

theorem bicausal_cut_inverse (c : State E ≃L[ℝ] State F)
    (hc : CausalBridgeOn Set.univ c) (hi : CausalBridgeOn Set.univ c.symm)
    (k : Fin n) (u : Cut E k) :
    cutMap (c.symm : State F →L[ℝ] State E) k (cutMap (c : State E →L[ℝ] State F) k u) = u := by
  have he : cutRestrict k (cutExtend k u) = u := by
    funext j
    exact cutExtend_restrict_at k u j
  calc
    _ = cutMap (c.symm : State F →L[ℝ] State E) k
        (cutMap (c : State E →L[ℝ] State F) k (cutRestrict k (cutExtend k u))) := by rw [he]
    _ = cutRestrict k (cutExtend k u) := by
        rw [cutMap_commute _ hc,cutMap_commute _ hi]
        simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    _ = u := he

theorem bicausal_prefix_finrank (c : State E ≃L[ℝ] State F)
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
    (hc : CausalBridgeOn Set.univ c) (hi : CausalBridgeOn Set.univ c.symm) (k : Fin n) :
    Module.finrank ℝ (Cut E k) = Module.finrank ℝ (Cut F k) := by
  let L := cutMap (c : State E →L[ℝ] State F) k
  have hinj : Function.Injective L :=
    Function.LeftInverse.injective (bicausal_cut_inverse c hc hi k)
  exact (LinearEquiv.ofBijective L ⟨hinj,cutMap_surjective c hc k⟩).finrank_eq

-- Diagonal blocks of two inverse causal maps are inverse by block_comp.
theorem diagonal_inverse_apply (c : State E ≃L[ℝ] State F)
    (hc : CausalBridgeOn Set.univ c) (hi : CausalBridgeOn Set.univ c.symm)
    (i : Fin n) (v : E i) :
    block (c.symm : State F →L[ℝ] State E) i i
      (block (c : State E →L[ℝ] State F) i i v) = v := by
  classical
  have hh := block_comp (c.symm : State F →L[ℝ] State E)
    (c : State E →L[ℝ] State F) i i v
  have hsum : (∑ k : Fin n, block (c.symm : State F →L[ℝ] State E) i k
      (block (c : State E →L[ℝ] State F) k i v)) =
    block (c.symm : State F →L[ℝ] State E) i i
      (block (c : State E →L[ℝ] State F) i i v) := by
    apply Finset.sum_eq_single i
    · intro k hk hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [(causal_iff_zero_blocks _).1 hc k i hlt]; simp
      · rw [(causal_iff_zero_blocks _).1 hi i k hgt]; simp
    · simp
  rw [hsum] at hh
  have hval : block ((c.symm : State F →L[ℝ] State E).comp
    (c : State E →L[ℝ] State F)) i i v = v := by
    change coord i (c.symm (c (injectCoord i v))) = v
    rw [c.symm_apply_apply,coord_inject_same]
  exact hh.symm.trans hval

theorem bicausal_position_finrank (c : State E ≃L[ℝ] State F)
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
    (hc : CausalBridgeOn Set.univ c) (hi : CausalBridgeOn Set.univ c.symm) (i : Fin n) :
    Module.finrank ℝ (E i) = Module.finrank ℝ (F i) := by
  let L := (block (c : State E →L[ℝ] State F) i i).toLinearMap
  have hinj : Function.Injective L :=
    Function.LeftInverse.injective (diagonal_inverse_apply c hc hi i)
  have hsurj : Function.Surjective L := fun y =>
    ⟨block (c.symm : State F →L[ℝ] State E) i i y,
      diagonal_inverse_apply c.symm hi hc i y⟩
  exact (LinearEquiv.ofBijective L ⟨hinj,hsurj⟩).finrank_eq
end Blocks

end
end LTIntRelease.LTabs.A02
