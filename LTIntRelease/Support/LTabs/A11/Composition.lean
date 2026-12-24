/- Shared formal support for the paper results.
In the paper: Appendix A.1.
Related paper statements: Lemma 805. -/
import LTIntRelease.Support.LTabs.A11.Contracts
import LTIntRelease.Support.LTabs.A11.PrimitiveBounds

/- Generic accumulation of local approximation bounds, with all intermediate
   states kept in the common declared cube. No modern-model assumption. -/
namespace LTIntRelease.LTabs.A11
noncomputable section

/- Paper: Lemma 805 "Uniform composition" (Appendix A.1). -/
def errorFactor {d : ℕ} (P : Program d) : ℕ → ℝ
  | 0 => 0
  | l+1 => if h : l < P.depth then 1 + stepLip (P.op ⟨l,h⟩) * errorFactor P l
      else errorFactor P l

theorem errorFactor_nonneg {d : ℕ} (P : Program d) (l : ℕ) :
    0 ≤ errorFactor P l := by
  induction l with
  | zero => simp [errorFactor]
  | succ l ih =>
    by_cases h : l < P.depth
    · simp only [errorFactor,dif_pos h]
      exact add_nonneg zero_le_one (mul_nonneg (stepLip_nonneg _) ih)
    · simpa only [errorFactor,dif_neg h] using ih

theorem stepLip_ge_one {d : ℕ} (op : Primitive d) : 1 ≤ stepLip op := by
  unfold stepLip
  linarith [(Finset.sum_nonneg (fun j _ => opSlope_nonneg op j) : 0 ≤ ∑ j, opSlope op j)]

theorem errorFactor_succ_ge {d : ℕ} (P : Program d) (l : ℕ) :
    errorFactor P l ≤ errorFactor P (l+1) := by
  by_cases h : l < P.depth
  · simp only [errorFactor,dif_pos h]
    have hm := mul_le_mul_of_nonneg_right (stepLip_ge_one (P.op ⟨l,h⟩))
      (errorFactor_nonneg P l)
    linarith
  · simp only [errorFactor,dif_neg h,le_refl]

theorem errorFactor_mono {d : ℕ} (P : Program d) : Monotone (errorFactor P) :=
  monotone_nat_of_le_succ (errorFactor_succ_ge P)

def idealRadius {d : ℕ} (P : Program d) (R : ℝ) : ℕ → ℝ
  | 0 => R
  | l+1 => if h : l < P.depth then stepRadius (P.op ⟨l,h⟩) (idealRadius P R l)
      else idealRadius P R l

theorem idealRadius_nonneg {d : ℕ} (P : Program d) (R : ℝ) (hR : 0 ≤ R)
    (l : ℕ) : 0 ≤ idealRadius P R l := by
  induction l with
  | zero => exact hR
  | succ l ih =>
    by_cases h : l < P.depth
    · simp only [idealRadius,dif_pos h]
      exact stepRadius_nonneg _ _ ih
    · simpa only [idealRadius,dif_neg h] using ih

theorem idealRun_bound {d : ℕ} (P : Program d) (R : ℝ) (hR : 0 ≤ R)
    (u : Stream d) (hu : Cube R u) (l : ℕ) :
    Cube (idealRadius P R l) (run P u l) := by
  induction l with
  | zero => exact hu
  | succ l ih =>
    by_cases h : l < P.depth
    · simp only [idealRadius,run,dif_pos h]
      exact step_bound _ _ _ (idealRadius_nonneg P R hR l) ih
    · simpa only [idealRadius,run,dif_neg h] using ih

def programCube {d : ℕ} (P : Program d) (R : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (P.depth+1), idealRadius P R l

theorem programCube_nonneg {d : ℕ} (P : Program d) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ programCube P R := by
  exact Finset.sum_nonneg (fun l _ => idealRadius_nonneg P R hR l)

theorem programCube_bound {d : ℕ} (P : Program d) (R : ℝ) (hR : 0 ≤ R)
    (u : Stream d) (hu : Cube R u) (l : ℕ) (hl : l ≤ P.depth) :
    Cube (programCube P R) (run P u l) := by
  apply cube_mono (idealRun_bound P R hR u hu l)
  unfold programCube
  exact Finset.single_le_sum (fun j _ => idealRadius_nonneg P R hR j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

theorem map_decode_encode {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (u : Stream d) :
    mapStream M.decode (mapStream M.encode u) = u := by
  funext i
  exact M.leftInverse (u i)

-- Homogeneous amplification of a possible initial discrepancy.
/- Paper: Lemma 805 "Uniform composition" (Appendix A.1). -/
def initialFactor {d : ℕ} (P : Program d) : ℕ → ℝ
  | 0 => 1
  | l+1 => if h : l < P.depth then stepLip (P.op ⟨l,h⟩) * initialFactor P l
      else initialFactor P l

theorem initialFactor_nonneg {d : ℕ} (P : Program d) (l : ℕ) :
    0 ≤ initialFactor P l := by
  induction l with
  | zero => simp [initialFactor]
  | succ l ih =>
    by_cases h : l < P.depth
    · simp only [initialFactor,dif_pos h]
      exact mul_nonneg (stepLip_nonneg _) ih
    · simpa only [initialFactor,dif_neg h] using ih

-- Initial and local approximation tolerances are independent.
/- Paper: Lemma 805 "Uniform composition" (Appendix A.1). -/
theorem physicalRun_close_initial {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (emb : A → Work d) (R₀ R δ e₀ : ℝ)
    (hδ : 0 ≤ δ) (he₀ : 0 ≤ e₀)
    (hM : ∀ (l : Fin P.depth) (u : Stream d), Cube R u →
      ∃ v : Stream d,
        M.block l (mapStream M.encode u) = mapStream M.encode v ∧
        Close v (step (P.op l) u) δ)
    (s : ℕ → A)
    (hinit : ∃ v : Stream d,
      physicalRun M s 0 = mapStream M.encode v ∧
      Close v (run P (fun i => emb (s i)) 0) e₀)
    (hi : ∀ l ≤ P.depth, Cube R₀ (run P (fun i => emb (s i)) l))
    (hsafe : ∀ l ≤ P.depth,
      R₀ + (δ*errorFactor P l + e₀*initialFactor P l) ≤ R)
    (l : ℕ) (hl : l ≤ P.depth) :
    physicalRun M s l = mapStream M.encode (decodedRun M s l) ∧
    Close (decodedRun M s l) (run P (fun i => emb (s i)) l)
      (δ*errorFactor P l + e₀*initialFactor P l) := by
  induction l with
  | zero =>
    obtain ⟨v,hp,hv⟩ := hinit
    have hd : decodedRun M s 0 = v := by
      unfold decodedRun
      rw [hp,map_decode_encode]
    constructor
    · rw [hd,hp]
    · rw [hd]
      simpa [errorFactor,initialFactor] using hv
  | succ l ih =>
    have hlt : l < P.depth := by omega
    obtain ⟨hp,hclose⟩ := ih (Nat.le_of_lt hlt)
    have hc : Cube R (decodedRun M s l) :=
      cube_mono (cube_of_close (hi l (Nat.le_of_lt hlt)) hclose)
        (hsafe l (Nat.le_of_lt hlt))
    obtain ⟨v,hv,he⟩ := hM ⟨l,hlt⟩ (decodedRun M s l) hc
    have hphysical : physicalRun M s (l+1) = mapStream M.encode v := by
      rw [physicalRun,dif_pos hlt,hp,hv]
    have hdecoded : decodedRun M s (l+1)=v := by
      unfold decodedRun
      rw [hphysical,map_decode_encode]
    constructor
    · rw [hdecoded,hphysical]
    · have hbudget : 0 ≤ δ*errorFactor P l + e₀*initialFactor P l :=
        add_nonneg (mul_nonneg hδ (errorFactor_nonneg P l))
          (mul_nonneg he₀ (initialFactor_nonneg P l))
      have hstep := step_close (P.op ⟨l,hlt⟩)
        (decodedRun M s l) (run P (fun i => emb (s i)) l)
        (δ*errorFactor P l + e₀*initialFactor P l) hbudget hclose
      have hh := close_trans he hstep
      rw [hdecoded,run,dif_pos hlt,errorFactor,dif_pos hlt,initialFactor,dif_pos hlt]
      exact close_mono hh (le_of_eq (by ring))

-- Exact initialization: retain the original statement and callers.
/- Paper: Lemma 805 "Uniform composition" (Appendix A.1). -/
theorem physicalRun_close {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (emb : A → Work d) (R₀ R δ : ℝ)
    (hδ : 0 ≤ δ) (hM : LocalContract M emb R δ)
    (s : ℕ → A)
    (hi : ∀ l ≤ P.depth, Cube R₀ (run P (fun i => emb (s i)) l))
    (hsafe : ∀ l ≤ P.depth, R₀ + δ*errorFactor P l ≤ R)
    (l : ℕ) (hl : l ≤ P.depth) :
    physicalRun M s l = mapStream M.encode (decodedRun M s l) ∧
    Close (decodedRun M s l) (run P (fun i => emb (s i)) l)
      (δ * errorFactor P l) := by
  have hinit : ∃ v : Stream d,
      physicalRun M s 0 = mapStream M.encode v ∧
      Close v (run P (fun i => emb (s i)) 0) 0 := by
    refine ⟨fun i=>emb (s i),?_,?_⟩
    · funext i
      exact hM.1 (s i)
    · intro i j
      simp [run]
  have hs : ∀ k ≤ P.depth,
      R₀ + (δ*errorFactor P k + 0*initialFactor P k) ≤ R := by
    intro k hk
    simpa only [zero_mul,add_zero] using hsafe k hk
  simpa only [zero_mul,add_zero] using
    physicalRun_close_initial M emb R₀ R δ 0 hδ le_rfl hM.2 s hinit hi hs l hl

theorem small_factor {d : ℕ} (P : Program d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ≤ P.depth, δ * errorFactor P l ≤ 1/8 := by
  let B := errorFactor P P.depth
  have hB : 0 ≤ B := errorFactor_nonneg P _
  have hp : 0 < 8*(B+1) := by positivity
  let δ : ℝ := 1/(8*(B+1))
  have hd : 0 < δ := div_pos zero_lt_one hp
  have hh : δ*(B+1) = 1/8 := by
    dsimp [δ]
    field_simp [show B+1 ≠ 0 by linarith]
    ring
  refine ⟨δ,hd,?_⟩
  intro l hl
  have hle : errorFactor P l ≤ B+1 := by
    have := errorFactor_mono P hl
    dsimp [B]
    linarith
  calc
    δ*errorFactor P l ≤ δ*(B+1) := mul_le_mul_of_nonneg_left hle hd.le
    _ = 1/8 := hh

-- The class contract has no desired output, table, recognizer or margin
-- assumption. The target appears only in the verified finite program.
theorem abstract_margin {d : ℕ} {A O : Type*}
    (belongs : ∀ {d : ℕ} {P : Program d}, Stack P A O → Prop)
    (hc : ClassContract A O belongs)
    (P : Program d) (emb : A → Work d) (r : O → Fin d)
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hemb : ∀ a j, |emb a j| ≤ R₀)
    (valid : (ℕ → A) → ℕ → Prop) (target : (ℕ → A) → ℕ → O)
    (hgap : ∀ s i, valid s i → ∀ b, b ≠ target s i →
      (1:ℝ) ≤ run P (fun t => emb (s t)) P.depth i (r (target s i)) -
        run P (fun t => emb (s t)) P.depth i (r b)) :
    ∃ M : Stack P A O, belongs M ∧ UniformRealizes (logits M) valid target := by
  let R := programCube P R₀
  have hR : 0 ≤ R := programCube_nonneg P R₀ hR₀
  obtain ⟨δ,hδ,hd⟩ := small_factor P
  obtain ⟨M,lam,e,hmem,hlam,he,helam,hM,hRead⟩ := hc d P emb r (R+1) δ
    (by linarith) hδ
  refine ⟨M,hmem,lam/2-2*e,by linarith,?_⟩
  intro s i hv b hb
  have hi : ∀ l ≤ P.depth, Cube R (run P (fun t => emb (s t)) l) :=
    fun l hl => programCube_bound P R₀ hR₀ _ (fun j c => hemb (s j) c) l hl
  have hsafe : ∀ l ≤ P.depth, R+δ*errorFactor P l ≤ R+1 := by
    intro l hl; linarith [hd l hl]
  obtain ⟨hp,hclose⟩ := physicalRun_close M emb R (R+1) δ hδ.le hM s hi hsafe
    P.depth le_rfl
  have hcube : Cube (R+1) (decodedRun M s P.depth) :=
    cube_mono (cube_of_close (hi P.depth le_rfl) hclose) (hsafe P.depth le_rfl)
  let u := decodedRun M s P.depth i
  let a := target s i
  have h1 := abs_le.mp (hclose i (r a))
  have h2 := abs_le.mp (hclose i (r b))
  have hδ' := hd P.depth le_rfl
  have hwork : (1:ℝ)/2 ≤ u (r a) - u (r b) := by
    dsimp [u,a] at *
    linarith [hgap s i hv b hb]
  obtain ⟨c,α,hα,hz⟩ := hRead u (hcube i)
  have hres := readout_gap (fun y => u (r y)) (M.readout (M.encode u))
    a b lam e c α (1/2) hlam.le hα (by norm_num) hwork hz
  unfold logits
  rw [hp]
  simpa [mapStream,u,a] using hres

end
end LTIntRelease.LTabs.A11
