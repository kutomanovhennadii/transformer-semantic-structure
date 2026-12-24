/- Lemmas for Section 1.6, Definitions 94 and 95: bridges between the reference operations C1 and C2
of Definition 95 (`causalAggregation`, `localUpdate`, on finite sequences of working states) and the
primitives of the library (`A11.step`, on streams `ℕ → Work d`); the run of a reference program on a
finite sequence is the run of the library program; the representation of an `A11.Stack`; the working
norm and the cube. Helpers for Theorem 96. -/
import LTIntRelease.Chapter01.Section06.Definitions

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs

/-- The stream of working states that continues a finite sequence of working states by zero. Only the
values at the positions of the sequence are used: the library step is a prefix map
(`A11.step_prefix`), so its value at a position of the sequence does not depend on the continuation. -/
def extendSequence {n D : ℕ} (u : WorkingSequence n D) : A11.Stream D :=
  fun j => if h : j < n then u ⟨j, h⟩ else 0

theorem extendSequence_apply {n D : ℕ} (u : WorkingSequence n D) (i : Fin n) :
    extendSequence u i = u i := by
  simp [extendSequence, i.2]

theorem sum_filter_le_eq_range {n : ℕ} (i : Fin n) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), g j = ∑ j ∈ Finset.range (i + 1), g j := by
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_range]
    have : (j : ℕ) ≤ i := hj
    omega
  · intro a _ b _ h
    exact Fin.ext h
  · intro m hm
    simp only [Finset.mem_range] at hm
    have hi := i.2
    refine ⟨⟨m, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show m ≤ (i : ℕ)
    omega
  · intro j _
    rfl

/-! ### Operation C1 and the mean operation of the library -/

/-- The coefficients of the mean operation of the library that performs the operation C1 with the
selected coordinates `sel` and the affine map `V`. -/
def meanSpecOf {D : ℕ} (sel : Finset (Fin D)) (V : WorkingState D →ᵃ[ℝ] WorkingState D) :
    A11.MeanSpec D :=
  ⟨fun c j => if c ∈ sel then V.linear (fun l => if j = l then 1 else 0) c else 0,
    fun c => if c ∈ sel then V 0 c else 0⟩

/-- If the rows of a mean operation `F` of the library on the selected coordinates are the affine
map `V`, and the other rows are zero, then `F` computes the causal aggregation C1. -/
theorem causalAggregation_eq_step_of_rows {D : ℕ} (sel : Finset (Fin D))
    (V : WorkingState D →ᵃ[ℝ] WorkingState D) (F : A11.MeanSpec D)
    (hsel : ∀ c ∈ sel, ∀ x, V x c = A11.affineValue (F.W c) (F.bias c) x)
    (hnot : ∀ c, c ∉ sel → F.W c = 0 ∧ F.bias c = 0) (n : ℕ) (u : WorkingSequence n D)
    (i : Fin n) :
    causalAggregation sel V n u i = A11.step (.mean F) (extendSequence u) i := by
  funext c
  simp only [A11.step, causalAggregation, extendSequence_apply]
  by_cases hc : c ∈ sel
  · simp only [hc, if_true]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), V (u j) c =
        ∑ t ∈ Finset.range (i + 1),
          A11.affineValue (F.W c) (F.bias c) (extendSequence u t) := by
      rw [← sum_filter_le_eq_range i
        (fun t => A11.affineValue (F.W c) (F.bias c) (extendSequence u t))]
      apply Finset.sum_congr rfl
      intro j _
      rw [hsel c hc, extendSequence_apply]
    rw [hsum]
    unfold A11.mean
    ring
  · obtain ⟨h1, h2⟩ := hnot c hc
    simp [hc, h1, h2, A11.mean, A11.affineValue]

/-! ### Operation C2 and the hinge operation of the library -/

/-- If the hidden units of a hinge operation `F` of the library are the affine forms `h` and its output
coefficients are the vector coefficients `cvec` on the selected coordinates (zero on the others), then
`F` computes the local update C2. -/
theorem localUpdate_eq_step_of_rows {D : ℕ} (sel : Finset (Fin D)) (F : A11.HingeSpec D)
    (h : Fin F.width → (WorkingState D →ᵃ[ℝ] ℝ)) (cvec : Fin F.width → WorkingState D)
    (hform : ∀ j x, h j x = A11.affineValue (F.W j) (F.bias j) x)
    (hout : ∀ c j, F.out c j = if c ∈ sel then cvec j c else 0) (n : ℕ)
    (u : WorkingSequence n D) (i : Fin n) :
    localUpdate sel h cvec n u i = A11.step (.hinges F) (extendSequence u) i := by
  funext c
  simp only [A11.step, localUpdate, extendSequence_apply]
  by_cases hc : c ∈ sel
  · simp only [hc, if_true, hout, hform, A11.hinge]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [max_comm]
  · simp [hc, hout]

/-- The operation of the library that a primitive performs is the operation C1 or C2
`primitiveOperation` of Definition 95. -/
theorem step_realized {D : ℕ} (op : A11.Primitive D) (n : ℕ) (u : WorkingSequence n D)
    (i : Fin n) :
    A11.step op (extendSequence u) i = primitiveOperation op n u i := by
  cases op with
  | mean F =>
    exact (causalAggregation_eq_step_of_rows Finset.univ (meanAffine F) F
      (fun c _ x => rfl) (fun c hc => absurd (Finset.mem_univ c) hc) n u i).symm
  | hinges F =>
    exact (localUpdate_eq_step_of_rows Finset.univ F (hingeAffine F) (fun h c => F.out c h)
      (fun j x => rfl) (fun c j => by simp) n u i).symm

/-! ### The run of a reference program -/

/-- The run of a list of library primitives on a stream. -/
def runList {D : ℕ} (L : List (A11.Primitive D)) (x : A11.Stream D) : A11.Stream D :=
  L.foldl (fun y op => A11.step op y) x

theorem runList_agree {D : ℕ} (L : List (A11.Primitive D)) :
    ∀ (n : ℕ) (u : WorkingSequence n D) (x : A11.Stream D), (∀ j : Fin n, x j = u j) →
      ∀ i : Fin n,
        runList L x i = (L.map primitiveOperation).foldl (fun v op => op n v) u i := by
  induction L with
  | nil =>
    intro n u x hx i
    simpa [runList] using hx i
  | cons op L ih =>
    intro n u x hx i
    show runList L (A11.step op x) i =
      (L.map primitiveOperation).foldl (fun v op => op n v) (primitiveOperation op n u) i
    refine ih n (primitiveOperation op n u) (A11.step op x) ?_ i
    intro j
    have hpre : A11.step op x j = A11.step op (extendSequence u) j := by
      apply A11.step_prefix op x (extendSequence u) j
      intro t ht
      have htn : t < n := lt_of_le_of_lt ht j.2
      have h1 := hx ⟨t, htn⟩
      have h2 := extendSequence_apply u ⟨t, htn⟩
      exact h1.trans h2.symm
    rw [hpre]
    exact step_realized op n u j

theorem run_eq_runList {D : ℕ} (P : A11.Program D) (x : A11.Stream D) :
    ∀ l, l ≤ P.depth → A11.run P x l = runList ((List.ofFn P.op).take l) x := by
  intro l
  induction l with
  | zero =>
    intro _
    simp [A11.run, runList]
  | succ l ih =>
    intro hl
    have hlt : l < P.depth := hl
    rw [A11.run, dif_pos hlt, ih hlt.le, List.take_succ]
    have : (List.ofFn P.op)[l]? = some (P.op ⟨l, hlt⟩) := by simp [hlt]
    rw [this]
    simp [runList, List.foldl_append]

/-- The run of the reference program of the operations C1 and C2 that a library program performs, on a
finite sequence of working states `u`, is the run of the library program on any stream `x` that
continues `u`; at the positions of `u` the two agree. -/
theorem programReference_run {D : ℕ} (P : A11.Program D) (n : ℕ) (u : WorkingSequence n D)
    (x : A11.Stream D) (hx : ∀ j : Fin n, x j = u j) (i : Fin n) :
    (programReference P).run u i = A11.run P x P.depth i := by
  rw [run_eq_runList P x P.depth le_rfl, List.take_of_length_le (by simp),
    runList_agree (List.ofFn P.op) n u x hx i]
  unfold ReferenceProgram.run programReference
  rw [List.map_ofFn]
  rfl

/-- The reference program of a library program consists of the operations C1 and C2. -/
theorem programReference_isElementary {D : ℕ} (P : A11.Program D) :
    (programReference P).IsElementary := by
  intro op hop
  simp only [programReference, List.mem_ofFn, Set.mem_range] at hop
  obtain ⟨l, rfl⟩ := hop
  cases hP : P.op l with
  | mean F =>
    left
    exact ⟨Finset.univ, meanAffine F, by simp [primitiveOperation, hP]⟩
  | hinges F =>
    right
    exact ⟨F.width, Finset.univ, hingeAffine F, fun h c => F.out c h, by
      simp [primitiveOperation, hP]⟩

theorem bosWordSequence_eq {A : Type*} {D : ℕ} (emb : Option A → WorkingState D) (p : List A)
    (x : ℕ → Option A) (hx0 : x 0 = none) (hx : ∀ j (hj : j < p.length), x (j + 1) = some p[j])
    (j : Fin (p.length + 1)) : emb (x j) = bosWordSequence emb p j := by
  refine Fin.cases ?_ (fun m => ?_) j
  · simp [bosWordSequence, hx0]
  · simp [bosWordSequence, hx m m.2]

/-! ### The representation of a stack, the working norm and the cube -/

/-- The representation of working states in the states of a stack (Definition 94): the encoding of
the stack and its left inverse, the inverse readout. -/
def stackRepresentation {d : ℕ} {P : A11.Program d} {A O : Type*} (M : A11.Stack P A O) :
    Representation d (A11.Work M.physicalWidth) :=
  ⟨M.encode, M.decode, M.leftInverse⟩

end
end LTIntRelease.LTInt.Ch1
