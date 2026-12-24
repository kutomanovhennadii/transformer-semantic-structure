/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Theorem 96. -/
import LTIntRelease.Support.LTabs.A11.Composition

/- Stronger readout contract for numerical interpolation.
   Positive score rescaling alone does not imply this contract. -/
namespace LTIntRelease.LTabs.A11
noncomputable section

def NumericReadoutContract {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (r : O → Fin d) (R e : ℝ) : Prop :=
  ∀ u : Work d, (∀ j, |u j| ≤ R) →
    ∀ b, |M.readout (M.encode u) b-u (r b)| ≤ e

/- Paper: Theorem 96 "Finite interpolation" (Section 1.6). -/
def NumericClassContract (A O : Type*)
    (belongs : ∀ {d : ℕ} {P : Program d}, Stack P A O → Prop) : Prop :=
  ∀ (d : ℕ) (P : Program d) (emb : A → Work d) (r : O → Fin d)
    (R δ e : ℝ), 0 ≤ R → 0 < δ → 0 < e →
    ∃ M : Stack P A O, belongs M ∧ LocalContract M emb R δ ∧
      NumericReadoutContract M r R e

theorem small_factor_for {d : ℕ} (P : Program d) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ≤ P.depth, δ*errorFactor P l ≤ η := by
  let B := errorFactor P P.depth
  have hB : 0 ≤ B := errorFactor_nonneg P _
  let δ := η/(B+1)
  have hd : 0 < δ := div_pos hη (by linarith)
  have hh : δ*(B+1)=η := by
    dsimp [δ]
    field_simp [show B+1 ≠ 0 by linarith]
  refine ⟨δ,hd,?_⟩
  intro l hl
  have hle : errorFactor P l ≤ B+1 := by
    have := errorFactor_mono P hl
    dsimp [B]
    linarith
  exact (mul_le_mul_of_nonneg_left hle hd.le).trans (le_of_eq hh)

theorem abstract_numeric {d : ℕ} {A O : Type*}
    (belongs : ∀ {d : ℕ} {P : Program d}, Stack P A O → Prop)
    (hc : NumericClassContract A O belongs)
    (P : Program d) (emb : A → Work d) (r : O → Fin d)
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hemb : ∀ a j, |emb a j| ≤ R₀)
    (valid : (ℕ → A) → ℕ → Prop)
    (target : (ℕ → A) → ℕ → O → ℝ)
    (hexact : ∀ s i, valid s i → ∀ b,
      run P (fun t => emb (s t)) P.depth i (r b) = target s i b)
    (η : ℝ) (hη : 0 < η) :
    ∃ M : Stack P A O, belongs M ∧ ∀ s i, valid s i → ∀ b,
      |logits M s i b-target s i b| ≤ η := by
  let R := programCube P R₀
  let e := min (1/2:ℝ) (η/2)
  have hR : 0 ≤ R := programCube_nonneg P R₀ hR₀
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1/2 := min_le_left _ _
  have he2 : e ≤ η/2 := min_le_right _ _
  obtain ⟨δ,hδ,hδ'⟩ := small_factor_for P e he
  obtain ⟨M,hmem,hM,hRead⟩ := hc d P emb r (R+1) δ e (by linarith) hδ he
  refine ⟨M,hmem,?_⟩
  intro s i hv b
  have hi : ∀ l ≤ P.depth, Cube R (run P (fun t => emb (s t)) l) :=
    fun l hl => programCube_bound P R₀ hR₀ _ (fun j c => hemb (s j) c) l hl
  have hsafe : ∀ l ≤ P.depth, R+δ*errorFactor P l ≤ R+1 := by
    intro l hl; linarith [hδ' l hl]
  obtain ⟨hp,hclose⟩ := physicalRun_close M emb R (R+1) δ hδ.le hM s hi hsafe
    P.depth le_rfl
  have hcube : Cube (R+1) (decodedRun M s P.depth) :=
    cube_mono (cube_of_close (hi P.depth le_rfl) hclose) (hsafe P.depth le_rfl)
  have hz := hRead (decodedRun M s P.depth i) (hcube i) b
  have hu := (hclose i (r b)).trans (hδ' P.depth le_rfl)
  rw [hexact s i hv b] at hu
  unfold logits
  rw [hp]
  change |M.readout (M.encode (decodedRun M s P.depth i)) b-target s i b| ≤ η
  exact (abs_sub_le _ (decodedRun M s P.depth i (r b)) _).trans
    ((add_le_add hz hu).trans (by linarith))

end
end LTIntRelease.LTabs.A11
