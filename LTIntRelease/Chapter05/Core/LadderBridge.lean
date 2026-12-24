/- Training risk and causal use.
In the paper: Sections 2.13, 5.1, 5.2.
Related paper statements: Definition 202, Definition 447, Lemma 449, Definition 454, Lemma 455,
  Theorem 456. -/
import LTIntRelease.Chapter05.Core.LadderTraining

/- The remaining bridge to the original language and the common interpretation of complete strings. The information-theoretic conclusion is not assumed. -/

namespace LTIntRelease.LTInt.P04

noncomputable section

open Finset P01R ContinuationTree

section Interpretation

variable {Ω W S : Type*} [Fintype Ω] [Fintype W] [Fintype S]
  [DecidableEq W] [DecidableEq S]

omit [Fintype W] in
/- Paper: Definition 202 "Interpretation of a complete string" (Section 2.13). -/
theorem interpretation_nonneg (μ : Ω → ℝ) (Y : Ω → W) (unit : Ω → S)
    (hμ : ∀ ω, 0 ≤ μ ω) (w : W) (s : Option S) :
    0 ≤ interpretation μ Y unit w s := by
  unfold interpretation
  split
  · split <;> norm_num
  · unfold push
    exact div_nonneg (Finset.sum_nonneg fun ω _ => hμ ω)
      (Finset.sum_nonneg fun ω _ => hμ ω)

omit [Fintype W] in
/- Paper: Definition 202 "Interpretation of a complete string" (Section 2.13);
   Lemma 455 "Refinement of the model distribution" (Section 5.2). -/
theorem interpretation_joint_marginal (μ : Ω → ℝ) (Y : Ω → W)
    (unit : Ω → S) (w : W) :
    ∑ s : Option S, push (fun ω => (Y ω, some (unit ω))) μ (w,s) = push Y μ w := by
  classical
  unfold push
  rw [← Finset.sum_fiberwise (univ.filter (fun ω => Y ω = w))
    (fun ω => some (unit ω)) μ]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp [Finset.filter_filter, and_comm]

omit [Fintype W] in
/- Paper: Definition 202 "Interpretation of a complete string" (Section 2.13);
   Lemma 455 "Refinement of the model distribution" (Section 5.2). -/
theorem interpretation_normalized (μ : Ω → ℝ) (Y : Ω → W) (unit : Ω → S)
    (w : W) : ∑ s : Option S, interpretation μ Y unit w s = 1 := by
  classical
  by_cases h : push Y μ w = 0
  · simp [interpretation, h]
  · simp only [interpretation, dif_neg h, ← Finset.sum_div]
    rw [interpretation_joint_marginal, div_self h]

end Interpretation

section Language

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

/- At a terminal prefix, any compatible natural realization has exactly that text, not a longer continuation after EOS or beyond the horizon. -/

theorem terminal_prefix_eq (eos : A) (N : ℕ) {x y : List A}
    (hend : ∃ pre, y = pre ++ [eos] ∧ eos ∉ pre)
    (hlen : y.length ≤ N) (hp : x <+: y)
    (hstop : eos ∈ x ∨ N ≤ x.length) : x = y := by
  rcases hstop with he | hn
  · by_contra hne
    obtain ⟨pre, hy, hno⟩ := hend
    have hlt : x.length < y.length := by
      apply lt_of_le_of_ne hp.length_le
      intro h
      exact hne (hp.eq_of_length h)
    have hl : x.length ≤ pre.length := by rw [hy] at hlt; simp at hlt; omega
    have hh : x <+: pre := List.prefix_of_prefix_length_le hp
      (by rw [hy]; exact List.prefix_append pre [eos]) hl
    exact hno (hh.mem he)
  · exact hp.eq_of_length_le (hlen.trans hn)

/-  The node sum uses actual language masses, not the terminal KL as a definition. -/

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1). -/
def prefixExcess (μ : Ω → ℝ) (Y : Ω → List A) (q : List A → A → ℝ)
    (eos : A) : ℕ → List A → ℝ
  | 0, _ => 0
  | n+1, x => if eos ∈ x then 0
      else cylP μ Y x * finiteKL (naturalNext μ Y q x) (q x) +
        ∑ a, prefixExcess μ Y q eos n (x ++ [a])

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Theorem 456 "Recognition hierarchy" (Section 5.2). -/
theorem prefixExcess_bridge (μ : Ω → ℝ) (Y : Ω → List A)
    (q : List A → A → ℝ) (eos : A) (hμ : ∀ ω, 0 ≤ μ ω)
    (n : ℕ) (x : List A) :
    weightedExcess (cylP μ Y x) (continuationTree eos (naturalNext μ Y q) q n x) =
      prefixExcess μ Y q eos n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases he : eos ∈ x
    · simp [prefixExcess, continuationTree, weightedExcess, he]
    · simp only [prefixExcess, continuationTree, weightedExcess, he, if_false]
      simp_rw [naturalNext_mass μ Y q hμ, ih]

/- The information-theoretic bound specialized to the actual finite-language masses and next-token model law. -/

/- Paper: Theorem 456 "Recognition hierarchy" (Section 5.2). -/
theorem actual_ladder_bound {S : Type*} [Fintype S]
    (μ : Ω → ℝ) (Y : Ω → List A) (q : List A → A → ℝ) (eos : A)
    (hμ : ∀ ω, 0 ≤ μ ω) (hend : ∀ ω, ∃ w, Y ω = w ++ [eos])
    (hq : ∀ x a, 0 < q x a) (hq1 : ∀ x, ∑ a, q x a = 1)
    (n : ℕ) (x : List A) (hx : 0 < cylP μ Y x)
    (κ : Leaf (continuationTree eos (naturalNext μ Y q) q n x) → S → ℝ)
    (hn : ∀ w s, 0 ≤ κ w s) (hk : ∀ w, ∑ s, κ w s = 1) :
    let t := continuationTree eos (naturalNext μ Y q) q n x
    let Δ := prefixExcess μ Y q eos n x
    let m := cylP μ Y x
    finiteKL (leafP t) (leafQ t) = Δ/m ∧
      totalVariation (leafP t) (leafQ t) ≤ Real.sqrt (Δ/(2*m)) ∧
      2*m*(totalVariation (interpreted κ (leafP t)) (interpreted κ (leafQ t)))^2 ≤ Δ ∧
      totalVariation (interpreted κ (leafP t)) (interpreted κ (leafQ t)) ≤ Real.sqrt (Δ/(2*m)) := by
  dsimp
  have hv := continuationTree_valid μ Y q eos hμ hend hq hq1 n x
  simpa only [prefixExcess_bridge μ Y q eos hμ] using
    terminal_ladder_bound _ hv _ hx κ hn hk

/-  The actual finite set of terminal strings, including horizon-stop without EOS. -/

def stoppedContinuation (eos : A) : ℕ → List A → List A → Prop
  | 0, _, w => w = []
  | n+1, x, w => if eos ∈ x then w = [] else
      ∃ a r, w = a::r ∧ stoppedContinuation eos n (x++[a]) r

theorem continuationTree_words (eos : A) (p q : List A → A → ℝ)
    (n : ℕ) (x w : List A) :
    (∃ l : Leaf (continuationTree eos p q n x), leafWord _ l = w) ↔
      stoppedContinuation eos n x w := by
  induction n generalizing x w with
  | zero =>
    simp [continuationTree, Leaf, leafWord, stoppedContinuation, eq_comm]
  | succ n ih =>
    by_cases he : eos ∈ x
    · have ht : continuationTree eos p q (n+1) x = (ContinuationTree.stop : ContinuationTree A) := by
        simp [continuationTree, he]
      have hh := congrArg (fun t : ContinuationTree A => ∃ l : Leaf t, leafWord t l = w) ht
      dsimp only at hh
      rw [hh]
      simp [Leaf, leafWord, stoppedContinuation, he, eq_comm]
    · have ht : continuationTree eos p q (n+1) x =
          ContinuationTree.step (p x) (q x) (fun a => continuationTree eos p q n (x++[a])) := by
        simp [continuationTree, he]
      have hh := congrArg (fun t : ContinuationTree A => ∃ l : Leaf t, leafWord t l = w) ht
      dsimp only at hh
      rw [hh]
      simp only [stoppedContinuation, he, if_false]
      constructor
      · rintro ⟨⟨a,l⟩, h⟩
        change a :: leafWord _ l = w at h
        exact ⟨a, leafWord _ l, h.symm, (ih (x++[a]) _).mp ⟨l,rfl⟩⟩
      · rintro ⟨a,r,rfl,hr⟩
        obtain ⟨l,hl⟩ := (ih (x++[a]) r).mpr hr
        exact ⟨⟨a,l⟩, by change a :: leafWord _ l = a::r; rw [hl]⟩

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2). -/
theorem stoppedContinuation_terminal (eos : A) (n : ℕ) (x w : List A)
    (h : stoppedContinuation eos n x w) :
    w.length ≤ n ∧ (eos ∈ x++w ∨ w.length = n) := by
  induction n generalizing x w with
  | zero =>
    change w = [] at h
    subst w
    simp
  | succ n ih =>
    by_cases he : eos ∈ x
    · have hw : w = [] := by simpa [stoppedContinuation, he] using h
      subst w
      simp [he]
    · simp only [stoppedContinuation, he, if_false] at h
      obtain ⟨a,r,rfl,hr⟩ := h
      obtain ⟨hlen,hs⟩ := ih (x++[a]) r hr
      constructor
      · simp; omega
      · rcases hs with hs | hs
        · left
          simpa [List.append_assoc] using hs
        · right
          simp [hs]

/- Every natural terminal leaf is an entire natural text, so its cylinder mass is exactly the probability of that complete text. -/

theorem terminal_leaf_text_eq (eos : A) (N : ℕ) (x w y : List A)
    (hx : x.length ≤ N)
    (hstop : stoppedContinuation eos (N-x.length) x w)
    (hend : ∃ pre, y = pre++[eos] ∧ eos ∉ pre) (hlen : y.length ≤ N)
    (hp : x++w <+: y) : x++w = y := by
  have hs := (stoppedContinuation_terminal eos _ x w hstop).2
  apply terminal_prefix_eq eos N hend hlen hp
  rcases hs with he | hw
  · exact Or.inl he
  · right
    simp only [List.length_append]
    omega

end Language

section PrefixRisk

variable {Ω A : Type*} [Fintype Ω] [DecidableEq A]

/-  One visit per next-token prediction: position i is represented by
the prefix of length i and its actual next symbol. -/

def prefixEdges (y : List A) : Finset (List A × A) :=
  univ.image (fun i : Fin y.length => (y.take i.val,y.get i))

theorem prefixEdges_mem_iff (y x : List A) (a : A) :
    (x,a) ∈ prefixEdges y ↔ x++[a] <+: y := by
  unfold prefixEdges
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hx : y.take i.val = x := congrArg Prod.fst hi
    have ha : y.get i = a := congrArg Prod.snd hi
    rw [← hx, ← ha]
    simpa using (List.take_prefix (i.val+1) y)
  · intro hp
    have hl := hp.length_le
    simp only [List.length_append, List.length_singleton] at hl
    have hlt : x.length < y.length := by omega
    let i : Fin y.length := ⟨x.length,hlt⟩
    have hx := List.prefix_iff_eq_take.mp ((List.prefix_append x [a]).trans hp)
    have ha := hp.getElem (i := x.length) (by simp : x.length < (x++[a]).length)
    refine Finset.mem_image.mpr ⟨i,mem_univ _,?_⟩
    apply Prod.ext
    · exact hx.symm
    · simpa [i] using ha.symm

theorem prefixEdges_card (y : List A) : (prefixEdges y).card = y.length := by
  unfold prefixEdges
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i j h
  apply Fin.ext
  have he := congrArg (fun z : List A × A => z.1.length) h
  simpa only [List.length_take, min_eq_left (Nat.le_of_lt i.isLt),
    min_eq_left (Nat.le_of_lt j.isLt)] using he

def allPrefixEdges (Y : Ω → List A) : Finset (List A × A) :=
  univ.biUnion (fun ω => prefixEdges (Y ω))

theorem prefix_visit_mass (μ : Ω → ℝ) (Y : Ω → List A) (x : List A) (a : A) :
    ∑ ω ∈ univ.filter (fun ω => (x,a) ∈ prefixEdges (Y ω)), μ ω =
      cylP μ Y (x++[a]) := by
  unfold cylP cyl
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp [prefixEdges_mem_iff]

/-  Regroup exact text risk by actual prefix/next-symbol pairs. -/

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1). -/
theorem textRisk_by_prefix (μ : Ω → ℝ) (Y : Ω → List A)
    (loss : List A × A → ℝ) :
    (∑ ω, μ ω * ∑ z ∈ prefixEdges (Y ω), loss z) =
      ∑ z ∈ allPrefixEdges Y, cylP μ Y (z.1++[z.2])*loss z := by
  classical
  calc
    _ = ∑ ω, ∑ z ∈ allPrefixEdges Y, if z ∈ prefixEdges (Y ω) then μ ω * loss z else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have he : (allPrefixEdges Y).filter (fun z => z ∈ prefixEdges (Y ω)) =
          prefixEdges (Y ω) := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · exact fun hz => hz.2
        · intro hz
          exact ⟨Finset.mem_biUnion.mpr ⟨ω,mem_univ _,hz⟩,hz⟩
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← prefix_visit_mass μ Y z.1 z.2, Finset.sum_mul, Finset.sum_filter]

/-  The total mass of visits equals expected length, not one. -/

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1). -/
theorem actual_expected_length (μ : Ω → ℝ) (Y : Ω → List A) :
    (∑ ω, μ ω * ((Y ω).length : ℝ)) =
      ∑ z ∈ allPrefixEdges Y, cylP μ Y (z.1++[z.2]) := by
  simpa [prefixEdges_card] using textRisk_by_prefix μ Y (fun _ => (1:ℝ))

end PrefixRisk

section ClassProbability

variable {W S : Type*} [Fintype W] [Fintype S] [DecidableEq S]

theorem interpreted_class_diff (κ : W → S → ℝ) (p q : W → ℝ)
    (hm : ∑ w, p w = ∑ w, q w) (hκ : ∀ w, ∑ s, κ w s = 1) (s : S) :
    |interpreted κ p s - interpreted κ q s| ≤
      totalVariation (interpreted κ p) (interpreted κ q) := by
  classical
  have he : ∑ s, interpreted κ p s = ∑ s, interpreted κ q s := by
    rw [interpreted_sum κ p hκ, interpreted_sum κ q hκ, hm]
  simpa using event_diff_le_tv (interpreted κ p) (interpreted κ q) {s} he

end ClassProbability

section ActualInterpretation

variable {Ω A S : Type*} [Fintype Ω] [Fintype A] [Fintype S]
  [DecidableEq A] [DecidableEq S] [DecidableEq Ω]

/- Paper: Definition 454 "Model distribution and its variants" (Section 5.2). -/
theorem natural_stopped_continuation (eos : A) (n : ℕ) (x w : List A)
    (hend : ∃ pre, x++w = pre++[eos] ∧ eos ∉ pre)
    (hlen : w.length ≤ n) : stoppedContinuation eos n x w := by
  induction n generalizing x w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simpa [stoppedContinuation] using hw
  | succ n ih =>
    by_cases he : eos ∈ x
    · have hx := terminal_prefix_eq eos (x++w).length hend le_rfl
          (List.prefix_append x w) (Or.inl he)
      have hl := congrArg List.length hx
      simp only [List.length_append] at hl
      have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
      simp [stoppedContinuation, he, hw]
    · cases w with
      | nil =>
        obtain ⟨pre,hp,_⟩ := hend
        simp only [List.append_nil] at hp
        exact (he (by rw [hp]; simp)).elim
      | cons a r =>
        simp only [stoppedContinuation, he, if_false]
        refine ⟨a,r,rfl,ih (x++[a]) r ?_ ?_⟩
        · simpa [List.append_assoc] using hend
        · simp at hlen
          omega

/-  Exact application of the independent language interpretation to the actual
terminal tree. The natural interpreted distribution is the old postType. -/

/- Paper: Theorem 456 "Recognition hierarchy" (Section 5.2). -/
theorem natural_ladder_interpretation (μ : Ω → ℝ) (Y : Ω → List A)
    (unit : Ω → S) (q : List A → A → ℝ) (eos : A) (N : ℕ) (x : List A)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (hend : ∀ ω, ∃ pre, Y ω = pre++[eos] ∧ eos ∉ pre)
    (hN : ∀ ω, (Y ω).length ≤ N) (hx : x.length ≤ N)
    (hm : 0 < cylP μ Y x) (s : S) :
    let t := continuationTree eos (naturalNext μ Y q) q (N-x.length) x
    interpreted (fun l : Leaf t => interpretation μ Y unit (x++leafWord t l))
      (leafP t) (some s) = postType μ Y unit x s := by
  classical
  dsimp
  let t := continuationTree eos (naturalNext μ Y q) q (N-x.length) x
  let word : Leaf t → List A := fun l => x++leafWord t l
  have hinj : Function.Injective word := by
    intro l l' h
    apply leafWord_injective t
    exact List.append_cancel_left h
  have hterm : ∀ l : Leaf t, stoppedContinuation eos (N-x.length) x (leafWord t l) :=
    fun l => (continuationTree_words eos (naturalNext μ Y q) q _ x _).mp ⟨l,rfl⟩
  have hmass : ∀ l : Leaf t, cylP μ Y x * leafP t l = push Y μ (word l) := by
    intro l
    rw [show cylP μ Y x * leafP t l = cylP μ Y (word l) from
      continuationTree_leaf_mass μ Y q eos hμ _ x l]
    unfold cylP cyl push
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun hp => terminal_leaf_text_eq eos N x (leafWord t l) (Y ω)
        hx (hterm l) (hend ω) (hN ω) hp |>.symm
    · intro he
      rw [he]
  have hpoint : ∀ l : Leaf t,
      leafP t l * interpretation μ Y unit (word l) (some s) =
        push (fun ω => (Y ω, some (unit ω))) μ (word l,some s) / cylP μ Y x := by
    intro l
    by_cases hz : push Y μ (word l) = 0
    · have hle : push (fun ω => (Y ω, some (unit ω))) μ (word l,some s) ≤
          push Y μ (word l) := by
        unfold push
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hμ ω)
        intro ω hω
        simp only [mem_filter,mem_univ,true_and,Prod.mk.injEq] at hω ⊢
        exact hω.1
      have hn : 0 ≤ push (fun ω => (Y ω, some (unit ω))) μ (word l,some s) := by
        unfold push
        exact Finset.sum_nonneg (fun ω _ => hμ ω)
      have he : push (fun ω => (Y ω, some (unit ω))) μ (word l,some s) = 0 := by linarith
      simp [interpretation,hz,he]
    · rw [interpretation, dif_neg hz]
      have h := hmass l
      field_simp [hz,hm.ne']
      rw [← hmass l]
      ring
  have hcover : ∀ ω ∈ (cyl Y x).filter (fun ω => unit ω = s),
      Y ω ∈ univ.image word := by
    intro ω hω
    have hp : x <+: Y ω := by simpa [cyl] using (mem_filter.mp hω).1
    obtain ⟨w,hw⟩ := hp
    have hl := hN ω
    rw [← hw, List.length_append] at hl
    have hs := natural_stopped_continuation eos (N-x.length) x w
      (by rw [hw]; exact hend ω) (by omega)
    obtain ⟨l,hlw⟩ := (continuationTree_words eos (naturalNext μ Y q) q _ x w).mpr hs
    exact mem_image.mpr ⟨l,mem_univ _,by dsimp [word]; rw [hlw,hw]⟩
  change (∑ l : Leaf t, leafP t l * interpretation μ Y unit (word l) (some s)) =
      postType μ Y unit x s
  simp_rw [hpoint]
  rw [← Finset.sum_div]
  unfold postType
  congr 1
  let joint : List A → ℝ := fun y => push (fun ω => (Y ω, some (unit ω))) μ (y,some s)
  change (∑ l : Leaf t, joint (word l)) = _
  have hj : (∑ y ∈ univ.image word, joint y) = ∑ l : Leaf t, joint (word l) :=
    Finset.sum_image (fun _ _ _ _ h => hinj h)
  rw [← hj]
  dsimp [joint]
  unfold push typeMass
  rw [← Finset.sum_fiberwise_of_maps_to hcover μ]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter,mem_univ,true_and,Prod.mk.injEq,Option.some.injEq,cyl]
  obtain ⟨l,_,hl⟩ := mem_image.mp hy
  constructor
  · rintro ⟨hY,hS⟩
    exact ⟨⟨by rw [hY,← hl]; exact List.prefix_append _ _,hS⟩,hY⟩
  · rintro ⟨⟨_,hS⟩,hY⟩
    exact ⟨hY,hS⟩

/- The language-specific form of the information-theoretic bound, without a free interpretation kernel. -/

/- Paper: Theorem 456 "Recognition hierarchy" (Section 5.2). -/
theorem semantic_ladder_bound (μ : Ω → ℝ) (Y : Ω → List A)
    (unit : Ω → S) (q : List A → A → ℝ) (eos : A) (N : ℕ) (x : List A)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (hend : ∀ ω, ∃ pre, Y ω = pre++[eos] ∧ eos ∉ pre)
    (hN : ∀ ω, (Y ω).length ≤ N) (hx : x.length ≤ N)
    (hq : ∀ x a, 0 < q x a) (hq1 : ∀ x, ∑ a, q x a = 1)
    (hm : 0 < cylP μ Y x) (s : S) :
    let t := continuationTree eos (naturalNext μ Y q) q (N-x.length) x
    let κ := fun l : Leaf t => interpretation μ Y unit (x++leafWord t l)
    |postType μ Y unit x s - interpreted κ (leafQ t) (some s)| ≤
      Real.sqrt (prefixExcess μ Y q eos (N-x.length) x/(2*cylP μ Y x)) := by
  classical
  dsimp
  let t := continuationTree eos (naturalNext μ Y q) q (N-x.length) x
  let κ := fun l : Leaf t => interpretation μ Y unit (x++leafWord t l)
  have he : interpreted κ (leafP t) (some s) = postType μ Y unit x s :=
    natural_ladder_interpretation μ Y unit q eos N x hμ hend hN hx hm s
  have hv := continuationTree_valid μ Y q eos hμ
    (fun ω => ⟨(hend ω).choose,(hend ω).choose_spec.1⟩) hq hq1 (N-x.length) x
  have hn : ∀ l z, 0 ≤ κ l z :=
    fun l z => interpretation_nonneg μ Y unit hμ _ _
  have hk : ∀ l, ∑ z, κ l z = 1 := fun l => interpretation_normalized μ Y unit _
  have hb := actual_ladder_bound μ Y q eos hμ
    (fun ω => ⟨(hend ω).choose,(hend ω).choose_spec.1⟩) hq hq1 _ x hm κ hn hk
  change |postType μ Y unit x s - interpreted κ (leafQ t) (some s)| ≤ _
  rw [← he]
  exact (interpreted_class_diff κ (leafP t) (leafQ t)
    ((leafP_sum t hv).trans (leafQ_sum t hv).symm) hk (some s)).trans hb.2.2.2

end ActualInterpretation

end

end LTIntRelease.LTInt.P04

