/- Lemmas for Section 1.6, Definition 95 and Theorem 96: the realization lemmas for the instances
`LengthStack` of the class of the component conditions (the form of `A11.abstract_numeric` and
`A11.abstract_margin` for texts of one fixed length), for a given initialization `emb` and a given
choice `r` of the output coordinates, as they are used under the class conditions of Definition 95
(which contain C0 and the injectivity of `r`); the initialization and the output coordinates of the
finite interpolation program satisfy these conditions; the interpolation of a finite table and of a
finite law of labels under the class conditions, at every context length not smaller than
`max |p| + 1`. -/
import LTIntRelease.Chapter01.Section06.Definitions
import LTIntRelease.Chapter01.Section06.Lemmas.Bridge
import LTIntRelease.Chapter01.Section06.Lemmas.LengthStacks
import LTIntRelease.Support.LTabs.A11.Interpolation

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11
open LTIntRelease.Literature.ModernCausal
open LTIntRelease.Literature.ModernCausal.FiniteReference
open LTIntRelease.Literature.ModernCausal.AnchorSimulation

/-- The realization lemma for a family of texts of the lengths `len x ≤ cap` (the numeric form). Under
the class conditions at the initialization `emb`, the choice `r` and the context length `cap`, there
is an instance `M` of the class whose scores at the position `pos x` of the text `txt x` approximate
the targets `target x`, to which the reference run of the program writes exactly into the coordinates
`r b`, to any accuracy `η > 0`. -/
theorem abstract_numeric_len {d : ℕ} {A O : Type*} {ι : Type*}
    (belongs : ∀ {d : ℕ} {P : Program d}, LengthStack P A O → Prop)
    (P : Program d) (emb : A → Work d) (r : O → Fin d) (cap : ℕ)
    (hc : ∀ R δ e : ℝ, 0 ≤ R → 0 < δ → 0 < e →
      ∃ M : LengthStack P A O, belongs M ∧ LengthLocalContract cap M emb R δ ∧
        LengthNumericReadoutContract M r R e)
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (hemb : ∀ a j, |emb a j| ≤ R₀)
    (len : ι → ℕ) (hlen : ∀ x, len x ≤ cap) (txt : ∀ x, Fin (len x) → A) (pos : ∀ x, Fin (len x))
    (target : ι → O → ℝ)
    (hexact : ∀ x b,
      run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) (r b) = target x b)
    (η : ℝ) (hη : 0 < η) :
    ∃ M : LengthStack P A O, belongs M ∧
      ∀ x b, |M.scores (len x) (txt x) (pos x) b - target x b| ≤ η := by
  let R := programCube P R₀
  let e := min (1/2:ℝ) (η/2)
  have hR : 0 ≤ R := programCube_nonneg P R₀ hR₀
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1/2 := min_le_left _ _
  have he2 : e ≤ η/2 := min_le_right _ _
  obtain ⟨δ, hδ, hδ'⟩ := small_factor_for P e he
  obtain ⟨M, hmem, hM, hRead⟩ := hc (R + 1) δ e (by linarith) hδ he
  refine ⟨M, hmem, ?_⟩
  intro x b
  have hcube0 : Cube R₀ (extendSequence (fun j => emb (txt x j))) :=
    cube_extendSequence _ R₀ hR₀ (fun i j => hemb _ _)
  have hi : ∀ l ≤ P.depth, Cube R (run P (extendSequence (fun j => emb (txt x j))) l) :=
    fun l hl => programCube_bound P R₀ hR₀ _ hcube0 l hl
  have hsafe : ∀ l ≤ P.depth, R + δ * errorFactor P l ≤ R + 1 := by
    intro l hl; linarith [hδ' l hl]
  obtain ⟨v, hv1, hv2⟩ := M.run_close emb cap R (R + 1) δ hR hδ.le hM (len x) (hlen x) (txt x)
    hi hsafe P.depth le_rfl
  have hclose : ∀ j, |v (pos x) j - run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) j|
      ≤ e := fun j =>
    ((abs_le_workingNorm (fun i => v i -
      run P (extendSequence (fun j => emb (txt x j))) P.depth i) (pos x) j).trans hv2).trans
      (hδ' P.depth le_rfl)
  have hbound : ∀ j, |v (pos x) j| ≤ R + 1 := by
    intro j
    have h1 := hclose j
    have h2 := hi P.depth le_rfl (pos x) j
    have h3 := abs_add_le (v (pos x) j -
      run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) j)
      (run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) j)
    simp only [sub_add_cancel] at h3
    linarith
  have hz := hRead (v (pos x)) hbound b
  have hu := hclose (r b)
  rw [hexact x b] at hu
  unfold LengthStack.scores
  rw [hv1]
  change |M.readout (M.encode (v (pos x))) b - target x b| ≤ η
  exact (abs_sub_le _ (v (pos x) (r b)) _).trans ((add_le_add hz hu).trans (by linarith))

/-- The realization lemma for a family of texts of the lengths `len x ≤ cap` (the margin form). Under
the class conditions at the initialization `emb`, the choice `r` and the context length `cap`, there
is an instance `M` of the class and `γ > 0` such that at the position `pos x` of the text `txt x` the
score of `tgt x` exceeds the score of every other symbol by at least `γ`, provided that the reference
run of the program separates the coordinates `r (tgt x)` and `r b` by at least `1`. -/
theorem abstract_margin_len {d : ℕ} {A O : Type*} {ι : Type*}
    (belongs : ∀ {d : ℕ} {P : Program d}, LengthStack P A O → Prop)
    (P : Program d) (emb : A → Work d) (r : O → Fin d) (cap : ℕ)
    (hc : ∀ R δ : ℝ, 0 ≤ R → 0 < δ →
      ∃ (M : LengthStack P A O) (lam e : ℝ), belongs M ∧ 0 < lam ∧ 0 ≤ e ∧ e < lam / 4 ∧
        LengthLocalContract cap M emb R δ ∧ LengthScoreContract M r R lam e)
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (hemb : ∀ a j, |emb a j| ≤ R₀)
    (len : ι → ℕ) (hlen : ∀ x, len x ≤ cap) (txt : ∀ x, Fin (len x) → A) (pos : ∀ x, Fin (len x))
    (tgt : ι → O)
    (hgap : ∀ x b, b ≠ tgt x →
      (1:ℝ) ≤ run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) (r (tgt x)) -
        run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) (r b)) :
    ∃ M : LengthStack P A O, belongs M ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ x b, b ≠ tgt x →
      γ ≤ M.scores (len x) (txt x) (pos x) (tgt x) - M.scores (len x) (txt x) (pos x) b := by
  let R := programCube P R₀
  have hR : 0 ≤ R := programCube_nonneg P R₀ hR₀
  obtain ⟨δ, hδ, hd⟩ := small_factor P
  obtain ⟨M, lam, e, hmem, hlam, he, helam, hM, hRead⟩ := hc (R + 1) δ (by linarith) hδ
  refine ⟨M, hmem, lam / 2 - 2 * e, by linarith, ?_⟩
  intro x b hb
  have hcube0 : Cube R₀ (extendSequence (fun j => emb (txt x j))) :=
    cube_extendSequence _ R₀ hR₀ (fun i j => hemb _ _)
  have hi : ∀ l ≤ P.depth, Cube R (run P (extendSequence (fun j => emb (txt x j))) l) :=
    fun l hl => programCube_bound P R₀ hR₀ _ hcube0 l hl
  have hsafe : ∀ l ≤ P.depth, R + δ * errorFactor P l ≤ R + 1 := by
    intro l hl; linarith [hd l hl]
  obtain ⟨v, hv1, hv2⟩ := M.run_close emb cap R (R + 1) δ hR hδ.le hM (len x) (hlen x) (txt x)
    hi hsafe P.depth le_rfl
  have hclose : ∀ j, |v (pos x) j - run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) j|
      ≤ δ * errorFactor P P.depth := fun j =>
    (abs_le_workingNorm (fun i => v i -
      run P (extendSequence (fun j => emb (txt x j))) P.depth i) (pos x) j).trans hv2
  have hbound : ∀ j, |v (pos x) j| ≤ R + 1 := by
    intro j
    have h1 := hclose j
    have h2 := hi P.depth le_rfl (pos x) j
    have h3 := abs_add_le (v (pos x) j -
      run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) j)
      (run P (extendSequence (fun j => emb (txt x j))) P.depth (pos x) j)
    simp only [sub_add_cancel] at h3
    have h4 := hsafe P.depth le_rfl
    linarith
  have hδ' := hd P.depth le_rfl
  obtain ⟨h1a, h1b⟩ := abs_le.mp (hclose (r (tgt x)))
  obtain ⟨h2a, h2b⟩ := abs_le.mp (hclose (r b))
  have hwork : (1:ℝ) / 2 ≤ v (pos x) (r (tgt x)) - v (pos x) (r b) := by
    linarith [hgap x b hb]
  obtain ⟨c, α, hα, hz⟩ := hRead (v (pos x)) hbound
  have hres := readout_gap (fun y => v (pos x) (r y)) (M.readout (M.encode (v (pos x))))
    (tgt x) b lam e c α (1 / 2) hlam.le hα (by norm_num) hwork hz
  unfold LengthStack.scores
  rw [hv1]
  change lam / 2 - 2 * e ≤ M.readout (M.encode (v (pos x))) (tgt x) -
    M.readout (M.encode (v (pos x))) b
  linarith

section Interpolation
variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O] [Nonempty A]

/-- The state of a token of `Option A` (the letters and the start symbol) in the working space of
the interpolation program is the indicator of its own coordinate (C0): the coordinate of the token
`a` is `regIndex (tokReg a)`, and the coordinates of different tokens are different. -/
theorem embedding_isInitialization (k : ℕ) :
    IsInitialization (fun a : Option A => regIndex A O k (tokReg a)) (embedding (O := O) k) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have := (regIndex A O k).injective h
    exact Sum.inl_injective this
  · intro a c
    simp only [embedding, fromReg]
    by_cases h : c = regIndex A O k (tokReg a)
    · simp [h]
    · have h' : (regIndex A O k).symm c ≠ tokReg a := fun h' => h (by rw [← h']; simp)
      simp [h, h']

/-- The output coordinates `u_b` of the interpolation program are pairwise different. -/
theorem outIndex_injective (k : ℕ) :
    Function.Injective (Reference.outIndex (A := A) (O := O) k) := by
  intro b c h
  have := (regIndex A O k).injective h
  simpa [outReg] using this

/-- The reference run of the interpolation program on the continuation by zero of the working states
of the text `bosText p` agrees at the last position with the library run on the stream of the word `p`
with the start symbol: the two streams agree at all positions of the text, and the run is a prefix
map. -/
theorem run_bosText {k : ℕ} (F : FFSpec (dim A O k)) (p : List A) (b : O) :
    run (Interpolation.interpolationProgram F)
        (extendSequence (fun j : Fin (p.length + 1) => embedding (O := O) k (bosText p j)))
        (Interpolation.interpolationProgram F).depth (Fin.last p.length)
        (Reference.outIndex (A := A) k b) =
      run (Interpolation.interpolationProgram F)
        (fun j => embedding (O := O) k (bosStream (FiniteIdeal.streamOf p) j))
        4 p.length (Reference.outIndex (A := A) k b) := by
  rw [Interpolation.interpolation_depth]
  refine congrFun (run_prefix (Interpolation.interpolationProgram F) 4 _ _ p.length ?_) _
  intro j hj
  have hjn : j < p.length + 1 := Nat.lt_succ_of_le hj
  rw [extendSequence_of_lt _ hjn, ← bosStream_streamOf p ⟨j, hjn⟩]

/-- The table `v` written exactly by a program `F` of the interpolation (the working coordinates
`u_b` of the output symbols at the last position of the word `p` with the start symbol) is
approximated to any accuracy `η > 0` by an instance of a class that satisfies the strong conditions
of Definition 95, at every context length `cap` that is not smaller than the lengths `|p| + 1` of the
texts of the words `p` of `D`. The program does not depend on `η`, on `cap` and on the class. -/
theorem finite_numeric_len (D : Finset (List A)) (k : ℕ)
    (v : List A → O → ℝ) (F : FFSpec (dim A O k))
    (hF : ∀ p ∈ D, ∀ b,
      run (Interpolation.interpolationProgram F)
        (fun j => embedding (O := O) k (bosStream (FiniteIdeal.streamOf p) j))
        4 p.length (Reference.outIndex (A := A) k b) = v p b)
    (cap : ℕ) (hcap : ∀ p ∈ D, p.length + 1 ≤ cap)
    (belongs : ∀ {d : ℕ} {P : Program d}, LengthStack P (Option A) O → Prop)
    (hc : StrongComponentConditions (Option A) O cap belongs) (η : ℝ) (hη : 0 < η) :
    ∃ M : LengthStack (Interpolation.interpolationProgram F) (Option A) O, belongs M ∧
      ∀ p ∈ D, ∀ b, |M.wordScores p b - v p b| ≤ η := by
  obtain ⟨M, hmem, hm⟩ := abstract_numeric_len belongs (Interpolation.interpolationProgram F)
    (embedding (O := O) k) (Reference.outIndex (A := A) k) cap
    (fun R δ e hR hδ he' => hc _ _ _ _ _ R δ e (embedding_isInitialization k)
      (outIndex_injective k) hR hδ he')
    1 zero_le_one (embedding_bound k)
    (fun x : ↥D => x.1.length + 1) (fun x => hcap x.1 x.2)
    (fun x => bosText x.1) (fun x => Fin.last x.1.length) (fun x b => v x.1 b)
    (fun x b => by rw [run_bosText F x.1 b]; exact hF x.1 x.2 b) η hη
  exact ⟨M, hmem, fun p hp b => hm ⟨p, hp⟩ b⟩

/-- Every law `f` of labels of a finite set `D` of words is uniformly strictly realized by an instance
of a class that satisfies the weak conditions of Definition 95, at every context length `cap` that is
not smaller than the lengths `|p| + 1` of the texts of the words `p` of `D`. The program `F` depends
on `f` only, not on `cap` and not on the class. -/
theorem finite_labels_len (D : Finset (List A)) (k : ℕ) (hlen : ∀ p ∈ D, p.length ≤ k)
    (f : List A → O) :
    ∃ F : FFSpec (dim A O k), F.width = max 1 D.card ∧
      ∀ cap : ℕ, (∀ p ∈ D, p.length + 1 ≤ cap) →
      ∀ belongs : ∀ {d : ℕ} {P : Program d}, LengthStack P (Option A) O → Prop,
        WeakComponentConditions (Option A) O cap belongs →
          ∃ M : LengthStack (Interpolation.interpolationProgram F) (Option A) O, belongs M ∧
            UniformlyStrictlyRealized D f (fun p b => M.wordScores p b) := by
  let v : List A → O → ℝ := fun p b => if b = f p then 1 else 0
  obtain ⟨F, hF, h⟩ := Interpolation.finite_exact D k hlen v
  refine ⟨F, hF, fun cap hcap belongs hc => ?_⟩
  have he : ∀ (x : ↥D) b, b ≠ f x.1 →
      (1:ℝ) ≤ run (Interpolation.interpolationProgram F)
        (extendSequence (fun j : Fin (x.1.length + 1) => embedding (O := O) k (bosText x.1 j)))
        (Interpolation.interpolationProgram F).depth (Fin.last x.1.length)
        (Reference.outIndex (A := A) k (f x.1)) -
      run (Interpolation.interpolationProgram F)
        (extendSequence (fun j : Fin (x.1.length + 1) => embedding (O := O) k (bosText x.1 j)))
        (Interpolation.interpolationProgram F).depth (Fin.last x.1.length)
        (Reference.outIndex (A := A) k b) := by
    intro x b hb
    rw [run_bosText F x.1 (f x.1), run_bosText F x.1 b, h x.1 x.2 (f x.1), h x.1 x.2 b]
    simp [v, hb]
  obtain ⟨M, hmem, γ, hγ, hm⟩ := abstract_margin_len belongs (Interpolation.interpolationProgram F)
    (embedding (O := O) k) (Reference.outIndex (A := A) k) cap
    (fun R δ hR hδ => hc _ _ _ _ _ R δ (embedding_isInitialization k)
      (outIndex_injective k) hR hδ)
    1 zero_le_one (embedding_bound k)
    (fun x : ↥D => x.1.length + 1) (fun x => hcap x.1 x.2)
    (fun x => bosText x.1) (fun x => Fin.last x.1.length) (fun x => f x.1) he
  exact ⟨M, hmem, γ, hγ, fun p hp b hb => hm ⟨p, hp⟩ b hb⟩

/-- The finite program `F` of the interpolation, written in the operations C1 and C2: at the last
position of the word `p` with the start symbol the run of the reference program of `F` gives the
same values as the library run of `F` on the stream of the word `p` (the working states of the
word and the library stream agree at all positions of the word). -/
theorem programReference_run_word {k : ℕ} (F : FFSpec (dim A O k)) (p : List A) (b : O) :
    ((programReference (Interpolation.interpolationProgram F)).run
        (bosWordSequence (embedding (O := O) k) p)) (Fin.last p.length) (Reference.outIndex (A := A) k b) =
      run (Interpolation.interpolationProgram F)
        (fun j => embedding (O := O) k (bosStream (FiniteIdeal.streamOf p) j))
        4 p.length (Reference.outIndex (A := A) k b) := by
  have h := programReference_run (Interpolation.interpolationProgram F) (p.length + 1)
    (bosWordSequence (embedding (O := O) k) p)
    (fun j => embedding (O := O) k (bosStream (FiniteIdeal.streamOf p) j))
    (fun j => bosWordSequence_eq (embedding (O := O) k) p (bosStream (FiniteIdeal.streamOf p)) rfl
      (fun m hm => by simp [bosStream, FiniteIdeal.streamOf_get p m hm]) j) (Fin.last p.length)
  rw [h]
  simp [Interpolation.interpolation_depth]

end Interpolation

end
end LTIntRelease.LTInt.Ch1
