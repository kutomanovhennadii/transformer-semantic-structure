/- Shared formal support for the paper results.
In the paper: Section 1.4.
Related paper statements: Definition 45, Theorem 46, Theorem 47, Proposition 48. -/
import LTIntRelease.Support.LTabs.A01.Algebra
import LTIntRelease.Support.LTabs.A01.Norms

namespace LTIntRelease.LTabs.A01
open Set Filter
open scoped BigOperators Topology
noncomputable section

section StateDifferential
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/- Paper: Definition 45 "Partial derivatives" (Section 1.4). -/
def jacobianState (f : State E × Θ → State F) (z : State E × Θ) :
    State E →L[ℝ] State F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (State E) Θ)

/- Paper: Definition 45 "Partial derivatives" (Section 1.4). -/
def jacobianParam (f : State E × Θ → State F) (z : State E × Θ) :
    Θ →L[ℝ] State F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (State E) Θ)

/- Paper: Definition 45 "Partial derivatives" (Section 1.4);
   Theorem 46 "Causality of the derivative" (Section 1.4). -/
def derivativeBlock (f : State E × Θ → State F) (z : State E × Θ)
    (i j : Fin n) : E j →L[ℝ] F i := block (jacobianState f z) i j

/- Paper: Theorem 46 "Causality of the derivative" (Section 1.4). -/
theorem forbidden_block_zero (R : Fin n → Fin n → Prop)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (ho : IsOpen U) (hc : DependsOnOn R U f)
    (z : State E × Θ) (hz : z ∈ U) (hd : DifferentiableAt ℝ f z)
    (i j : Fin n) (hij : ¬R i j) :
    derivativeBlock f z i j = 0 := by
  ext v
  let q : State E × Θ := (injectCoord j v,0)
  let p : ℝ → State E × Θ := fun t => z+t • q
  have hp : HasDerivAt p q 0 := by
    simpa [p] using ((hasDerivAt_id (0:ℝ)).smul_const q).const_add z
  have hp0 : p 0 = z := by simp [p]
  have hloc : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ U :=
    hp.continuousAt.eventually (by simpa [hp0] using ho.mem_nhds hz)
  have heq : (fun t => f (p t) i) =ᶠ[𝓝 (0:ℝ)] (fun _ => f z i) := by
    filter_upwards [hloc] with t ht
    apply hc (p t) z ht hz
    · simp [p,q]
    · intro k hk
      have hkj : k ≠ j := fun h => hij (h ▸ hk)
      have hinj : injectCoord j v k = 0 := coord_inject_other k j hkj v
      simp [p,q,hinj]
  have hf : HasFDerivAt f (fderiv ℝ f z) (p 0) := by
    rw [hp0]
    exact hd.hasFDerivAt
  have hg : HasDerivAt (fun t => f (p t)) (fderiv ℝ f z q) 0 :=
    hf.comp_hasDerivAt 0 hp
  have hgi : HasDerivAt (fun t => f (p t) i) ((fderiv ℝ f z q) i) 0 :=
    hasDerivAt_pi.mp hg i
  have hzero : HasDerivAt (fun t => f (p t) i) 0 0 :=
    (hasDerivAt_const (0:ℝ) (f z i)).congr_of_eventuallyEq heq
  have he := hgi.unique hzero
  exact he

theorem full_derivative_split (f : State E × Θ → State F)
    (z : State E × Θ) (v : State E) (η : Θ) :
    fderiv ℝ f z (v,η) = jacobianState f z v + jacobianParam f z η := by
  change fderiv ℝ f z (v,η) =
    fderiv ℝ f z (v,0) + fderiv ℝ f z (0,η)
  rw [← map_add]
  congr 1
  ext <;> simp
end StateDifferential

section PrefixDifferential
variable {X Y X' Y' Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup X'] [NormedSpace ℝ X']
variable [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- R is the input restriction extended by the identity on the shared parameters.
    The equality is on an actual neighbourhood, not just on a thin data set. -/
theorem derivative_prefix_commutes (F : X × Θ → Y) (G : X' × Θ → Y')
    (R : (X × Θ) →L[ℝ] (X' × Θ)) (S : Y →L[ℝ] Y')
    (z : X × Θ) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G (R z))
    (he : (fun w => S (F w)) =ᶠ[𝓝 z] (fun w => G (R w))) :
    S.comp (fderiv ℝ F z) = (fderiv ℝ G (R z)).comp R := by
  have h1 : HasFDerivAt (fun w => S (F w)) (S.comp (fderiv ℝ F z)) z :=
    S.hasFDerivAt.comp z hF.hasFDerivAt
  have h2 : HasFDerivAt (fun w => G (R w)) ((fderiv ℝ G (R z)).comp R) z :=
    hG.hasFDerivAt.comp z R.hasFDerivAt
  exact h1.unique (h2.congr_of_eventuallyEq he)

theorem parameter_prefix_commutes (F : X × Θ → Y) (G : X' × Θ → Y')
    (r : X →L[ℝ] X') (s : Y →L[ℝ] Y')
    (z : X × Θ) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G (r z.1,z.2))
    (he : (fun w => s (F w)) =ᶠ[𝓝 z] (fun w => G (r w.1,w.2))) :
    ∀ η : Θ, s (fderiv ℝ F z (0,η)) =
      fderiv ℝ G (r z.1,z.2) (0,η) := by
  let R : (X × Θ) →L[ℝ] (X' × Θ) :=
    (r.comp (ContinuousLinearMap.fst ℝ X Θ)).prod (ContinuousLinearMap.snd ℝ X Θ)
  have h := derivative_prefix_commutes F G R s z hF hG he
  intro η
  have hh := congrArg (fun T : (X × Θ) →L[ℝ] Y' => T (0,η)) h
  simpa [R] using hh
end PrefixDifferential

section StackDifferential
variable {X : ℕ → Type*} {Θ : Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
def differentialStep (f : ParamStep X Θ) (l : ℕ) (z : X l × Θ) :
    (X l × Θ) →L[ℝ] (X (l+1) × Θ) :=
  (fderiv ℝ (f l) z).prod (ContinuousLinearMap.snd ℝ (X l) Θ)

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
def diffRun (f : ParamStep X Θ) (z : X 0 × Θ) :
    (l : ℕ) → (X 0 × Θ) →L[ℝ] (X l × Θ)
  | 0 => ContinuousLinearMap.id ℝ _
  | l+1 => (differentialStep f l (runOn f l z)).comp (diffRun f z l)

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
theorem derivative_run (f : ParamStep X Θ) (z : X 0 × Θ) (L : ℕ)
    (h : ∀ l < L, DifferentiableAt ℝ (f l) (runOn f l z)) :
    HasFDerivAt (runOn f L) (diffRun f z L) z := by
  induction L with
  | zero => exact hasFDerivAt_id z
  | succ l ih =>
    have hstep : HasFDerivAt (jointStep f l)
        (differentialStep f l (runOn f l z)) (runOn f l z) :=
      ((h l (by omega)).hasFDerivAt).prodMk hasFDerivAt_snd
    exact hstep.comp z (ih (fun k hk => h k (by omega)))

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
theorem differentialStep_apply (f : ParamStep X Θ) (l : ℕ)
    (z : X l × Θ) (v : X l) (η : Θ) :
    differentialStep f l z (v,η) =
      (fderiv ℝ (f l) z (v,0) + fderiv ℝ (f l) z (0,η),η) := by
  apply Prod.ext
  · change fderiv ℝ (f l) z (v,η) = _
    rw [← map_add]
    congr 1
    ext <;> simp
  · rfl

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4);
   Proposition 48 "Decomposition of blocks over paths" (Section 1.4). -/
def linProp (B : (l : ℕ) → X l →L[ℝ] X (l+1)) :
    (l : ℕ) → X 0 →L[ℝ] X l
  | 0 => ContinuousLinearMap.id ℝ _
  | l+1 => (B l).comp (linProp B l)

@[simp] theorem linProp_zero (B : (l : ℕ) → X l →L[ℝ] X (l+1)) :
    linProp B 0 = ContinuousLinearMap.id ℝ _ := rfl

@[simp] theorem linProp_succ (B : (l : ℕ) → X l →L[ℝ] X (l+1)) (l : ℕ) :
    linProp B (l+1) = (B l).comp (linProp B l) := rfl
end StackDifferential

section Paths
variable {n : ℕ} {E : ℕ → Fin n → Type*}
variable [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]

/- Paper: Proposition 48 "Decomposition of blocks over paths" (Section 1.4). -/
/-- Recursive finite sum over position paths, preserving each intermediate type. -/
def pathBlock (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1))) :
    (l : ℕ) → (i j : Fin n) → E 0 j → E l i
  | 0,i,j,v => injectCoord j v i
  | l+1,i,j,v => ∑ k : Fin n, block (B l) i k (pathBlock B l k j v)

/- Paper: Proposition 48 "Decomposition of blocks over paths" (Section 1.4). -/
theorem block_linProp_path_sum
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1))) (L : ℕ) :
    ∀ i j (v : E 0 j), block (linProp B L) i j v = pathBlock B L i j v := by
  induction L with
  | zero => intro i j v; rfl
  | succ l ih =>
    intro i j v
    rw [linProp_succ,block_comp]
    simp only [pathBlock,ih]

/- Paper: Proposition 48 "Decomposition of blocks over paths" (Section 1.4). -/
theorem forbidden_path_block_zero
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1)))
    (R : ℕ → Fin n → Fin n → Prop)
    (h : ∀ l i j, ¬R l i j → block (B l) i j = 0) (L : ℕ) :
    ∀ i j, ¬reach R L i j → block (linProp B L) i j = 0 := by
  induction L with
  | zero =>
    intro i j hn
    ext v
    change injectCoord j v i = 0
    exact coord_inject_other i j hn v
  | succ l ih =>
    intro i j hn
    ext v
    rw [linProp_succ,block_comp]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : R l i k
    · have hkj : ¬reach R l k j := fun hj => hn ⟨k,hk,hj⟩
      rw [ih k j hkj]
      simp
    · rw [h l i k hk]
      rfl
end Paths

section FiberCalculus
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

abbrev Selected (E : Fin n → Type*) (R : Fin n → Fin n → Prop) (i : Fin n) :=
  (j : {j : Fin n // R i j}) → E j.val

abbrev Forbidden (E : Fin n → Type*) (R : Fin n → Fin n → Prop) (i : Fin n) :=
  (j : {j : Fin n // ¬ R i j}) → E j.val

/-- Local section of selection: the omitted coordinates are held at z. -/
def fillSelected (R : Fin n → Fin n → Prop) (i : Fin n)
    (z : State E × Θ) (w : Selected E R i × Θ) : State E × Θ := by
  classical
  exact (fun j => if hj : R i j then w.1 ⟨j,hj⟩ else z.1 j,w.2)

theorem fillSelected_right (R : Fin n → Fin n → Prop) (i : Fin n)
    (z : State E × Θ) (w : Selected E R i × Θ) :
    selectInput R i (fillSelected R i z w) = w := by
  classical
  apply Prod.ext
  · funext j
    simp [selectInput,fillSelected,j.property]
  · rfl

theorem fillSelected_self (R : Fin n → Fin n → Prop) (i : Fin n)
    (z : State E × Θ) :
    fillSelected R i z (selectInput R i z) = z := by
  classical
  apply Prod.ext
  · funext j
    by_cases hj : R i j <;> simp [fillSelected,selectInput,hj]
  · rfl

theorem fillSelected_contDiff (R : Fin n → Fin n → Prop) (i : Fin n)
    (z : State E × Θ) :
    ContDiff ℝ 1 (fillSelected R i z) := by
  classical
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    by_cases hj : R i j
    · simpa [fillSelected,hj] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : {j : Fin n // R i j} => E j.val)
          (⟨j,hj⟩ : {j : Fin n // R i j})).contDiff.comp contDiff_fst
    · simpa [fillSelected,hj] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : Selected E R i × Θ => z.1 j))
  · exact contDiff_snd

/- Paper: Theorem 46 "Causality of the derivative" (Section 1.4). -/
theorem selected_image_open (R : Fin n → Fin n → Prop) (i : Fin n)
    (U : Set (State E × Θ)) (ho : IsOpen U) :
    IsOpen (selectInput R i '' U) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have hloc : ∀ᶠ w in 𝓝 (selectInput R i z), fillSelected R i z w ∈ U := by
    have hpre : IsOpen ((fillSelected R i z) ⁻¹' U) :=
      ho.preimage (fillSelected_contDiff R i z).continuous
    exact hpre.mem_nhds (by simpa only [mem_preimage,fillSelected_self] using hz)
  filter_upwards [hloc] with w hw
  exact ⟨fillSelected R i z w,hw,fillSelected_right R i z w⟩

/- Paper: Theorem 46 "Causality of the derivative" (Section 1.4). -/
def causalFactor (R : Fin n → Fin n → Prop) (i : Fin n)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (w : Selected E R i × Θ) : F i := by
  classical
  exact if hw : w ∈ selectInput R i '' U then f (Classical.choose hw) i else 0

/- Paper: Theorem 46 "Causality of the derivative" (Section 1.4). -/
theorem causalFactor_eval (R : Fin n → Fin n → Prop) (i : Fin n)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (hc : DependsOnOn R U f) (z : State E × Θ) (hz : z ∈ U) :
    causalFactor R i U f (selectInput R i z) = f z i := by
  classical
  have hw : selectInput R i z ∈ selectInput R i '' U := ⟨z,hz,rfl⟩
  rw [causalFactor,dif_pos hw]
  have hspec := Classical.choose_spec hw
  have hs2 := congrArg Prod.snd hspec.2
  apply hc _ z hspec.1 hz hs2 i
  intro j hj
  exact congrFun (congrArg Prod.fst hspec.2) ⟨j,hj⟩

/- Paper: Theorem 46 "Causality of the derivative" (Section 1.4). -/
theorem causal_factor_contDiffOn (R : Fin n → Fin n → Prop) (i : Fin n)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (ho : IsOpen U) (hc : DependsOnOn R U f) (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (causalFactor R i U f) (selectInput R i '' U) := by
  classical
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hw
  let s := fillSelected R i z
  have hs : ContDiff ℝ 1 s := fillSelected_contDiff R i z
  have hs0 : s (selectInput R i z) = z := fillSelected_self R i z
  have hd : ContDiffAt ℝ 1 (fun w => f (s w) i) (selectInput R i z) := by
    have h := hf.contDiffAt (ho.mem_nhds hz)
    have hh : ContDiffAt ℝ 1 f (s (selectInput R i z)) := by simpa only [hs0] using h
    exact (coord i).contDiff.contDiffAt.comp _ (hh.comp _ hs.contDiffAt)
  have he : causalFactor R i U f =ᶠ[𝓝 (selectInput R i z)] (fun w => f (s w) i) := by
    have hloc : ∀ᶠ w in 𝓝 (selectInput R i z), s w ∈ U :=
      (ho.preimage hs.continuous).mem_nhds (by simpa only [mem_preimage,hs0] using hz)
    filter_upwards [hloc] with v hv
    have h := causalFactor_eval R i U f hc (s v) hv
    simpa only [s,fillSelected_right] using h
  exact (hd.congr_of_eventuallyEq he).contDiffWithinAt

/-- Vary exactly the forbidden coordinates, holding selected coordinates fixed. -/
def forbiddenInjection (R : Fin n → Fin n → Prop) (i : Fin n) :
    Forbidden E R i →L[ℝ] State E := by
  classical
  exact ContinuousLinearMap.pi fun j =>
    if hj : ¬R i j then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun k : {j : Fin n // ¬R i j} => E k.val) ⟨j,hj⟩
    else 0

def forbiddenBase (R : Fin n → Fin n → Prop) (i : Fin n) (z : State E) : State E := by
  classical
  exact fun j => if R i j then z j else 0

def fillForbidden (R : Fin n → Fin n → Prop) (i : Fin n)
    (z : State E × Θ) (q : Forbidden E R i) : State E × Θ :=
  (forbiddenBase R i z.1 + forbiddenInjection R i q,z.2)

def forbiddenFiber (R : Fin n → Fin n → Prop) (i : Fin n)
    (U : Set (State E × Θ)) (z : State E × Θ) : Set (Forbidden E R i) :=
  fillForbidden R i z ⁻¹' U

theorem fillForbidden_reconstruct (R : Fin n → Fin n → Prop) (i : Fin n)
    (z w : State E × Θ) (hp : z.2=w.2) (he : ∀ j, R i j → z.1 j=w.1 j) :
    fillForbidden R i z (fun j => w.1 j.val) = w := by
  classical
  apply Prod.ext
  · funext j
    by_cases hj : R i j
    · simp [fillForbidden,forbiddenBase,forbiddenInjection,hj,he j hj]
    · simp [fillForbidden,forbiddenBase,forbiddenInjection,hj]
  · exact hp

theorem hasFDerivAt_fillForbidden (R : Fin n → Fin n → Prop) (i : Fin n)
    (z : State E × Θ) (q : Forbidden E R i) :
    HasFDerivAt (fillForbidden R i z)
      ((forbiddenInjection (E := E) R i).prod (0 : Forbidden E R i →L[ℝ] Θ)) q := by
  exact ((forbiddenInjection (E := E) R i).hasFDerivAt.const_add
      (forbiddenBase R i z.1)).prodMk (hasFDerivAt_const z.2 q)

/- Paper: Theorem 46 "Causality of the derivative" (Section 1.4). -/
theorem zero_blocks_imply_depends_connected (R : Fin n → Fin n → Prop)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hconn : ∀ i z, z ∈ U → IsPreconnected (forbiddenFiber R i U z))
    (hzero : ∀ z, z ∈ U → ∀ i j, ¬R i j → derivativeBlock f z i j = 0) :
    DependsOnOn R U f := by
  classical
  intro x y hx hy hp i he
  let s := fillForbidden R i x
  let K := forbiddenFiber R i U x
  let g : Forbidden E R i → F i := fun q => f (s q) i
  have hK : IsOpen K :=
    ho.preimage (by
      unfold fillForbidden
      exact (continuous_const.add (forbiddenInjection R i).continuous).prodMk continuous_const)
  have hcx : IsPreconnected K := hconn i x hx
  have hd : ∀ q ∈ K, HasFDerivAt g (0 : Forbidden E R i →L[ℝ] F i) q := by
    intro q hq
    have hsq : s q ∈ U := hq
    have hfq := (hf.contDiffAt (ho.mem_nhds hsq)).differentiableAt (by norm_num)
    have h' := (coord i).hasFDerivAt.comp q
      (hfq.hasFDerivAt.comp q (hasFDerivAt_fillForbidden R i x q))
    have hn : (coord i).comp ((fderiv ℝ f (s q)).comp
        ((forbiddenInjection (E := E) R i).prod (0 : Forbidden E R i →L[ℝ] Θ))) = 0 := by
      ext v
      change jacobianState f (s q) (forbiddenInjection R i v) i = 0
      rw [block_apply_sum (jacobianState f (s q))]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : R i j
      · simp [forbiddenInjection,hj]
      · have hb := hzero (s q) hsq i j hj
        change block (jacobianState f (s q)) i j = 0 at hb
        rw [hb]
        rfl
    rwa [hn] at h'
  have hdiff : DifferentiableOn ℝ g K := fun q hq => (hd q hq).differentiableAt.differentiableWithinAt
  have h0 : K.EqOn (fderiv ℝ g) 0 := fun q hq => (hd q hq).fderiv
  let qx : Forbidden E R i := fun j => x.1 j.val
  let qy : Forbidden E R i := fun j => y.1 j.val
  have hsx : s qx = x := fillForbidden_reconstruct R i x x rfl (fun _ _ => rfl)
  have hsy : s qy = y := fillForbidden_reconstruct R i x y hp he
  have hkx : qx ∈ K := by change s qx ∈ U; rwa [hsx]
  have hky : qy ∈ K := by change s qy ∈ U; rwa [hsy]
  have h := hK.is_const_of_fderiv_eq_zero hcx hdiff h0 hkx hky
  simpa only [g,hsx,hsy] using h
end FiberCalculus

section ConcretePrefix
variable {E F : ℕ → Type*} {Θ : Type*}
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

def prefixCLM (E : ℕ → Type*) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, NormedSpace ℝ (E j)] {m n : ℕ} (h : m ≤ n) :
    FamilyState E n →L[ℝ] FamilyState E m :=
  Pi.compRightL ℝ (fun i : Fin n => E i.val) (Fin.castLE h)

theorem prefixCLM_apply {m n : ℕ} (h : m ≤ n) (x : FamilyState E n) :
    prefixCLM E h x = restrictPrefix h x := rfl

theorem family_derivative_prefix (cap : ℕ)
    (U : (n : ℕ) → Set (FamilyState E n × Θ))
    (f : (n : ℕ) → FamilyState E n × Θ → FamilyState F n)
    (ho : ∀ n, IsOpen (U n)) (hf : ∀ n, ContDiffOn ℝ 1 (f n) (U n))
    (hc : PrefixConsistentOn cap U f) {m n : ℕ}
    (hm : 0 < m) (h : m ≤ n) (hn : n ≤ cap) (z : FamilyState E n × Θ) (hz : z ∈ U n) :
    (∀ v : FamilyState E n,
      prefixCLM F h (fderiv ℝ (f n) z (v,0)) =
        fderiv ℝ (f m) (restrictPrefix h z.1,z.2) (restrictPrefix h v,0)) ∧
    (∀ η : Θ, prefixCLM F h (fderiv ℝ (f n) z (0,η)) =
        fderiv ℝ (f m) (restrictPrefix h z.1,z.2) (0,η)) := by
  let R : (FamilyState E n × Θ) →L[ℝ] (FamilyState E m × Θ) :=
    ((prefixCLM E h).comp (ContinuousLinearMap.fst ℝ _ Θ)).prod (ContinuousLinearMap.snd ℝ _ Θ)
  have hmem := (hc m n hm h hn z hz).1
  have hFn := (hf n).contDiffAt ((ho n).mem_nhds hz)
  have hFm := (hf m).contDiffAt ((ho m).mem_nhds hmem)
  have he : (fun w => prefixCLM F h (f n w)) =ᶠ[𝓝 z] (fun w => f m (R w)) := by
    filter_upwards [(ho n).mem_nhds hz] with w hw
    exact (hc m n hm h hn w hw).2
  have hh := derivative_prefix_commutes (f n) (f m) R (prefixCLM F h) z
    (hFn.differentiableAt (by norm_num)) (hFm.differentiableAt (by norm_num)) he
  constructor
  · intro v
    have hv := congrArg (fun L : (FamilyState E n × Θ) →L[ℝ] FamilyState F m => L (v,0)) hh
    simpa [R,prefixCLM_apply] using hv
  · intro η
    have hv := congrArg (fun L : (FamilyState E n × Θ) →L[ℝ] FamilyState F m => L (0,η)) hh
    simpa [R,prefixCLM_apply] using hv
end ConcretePrefix

end
end LTIntRelease.LTabs.A01
