/- Chapter 7, Section 7.6 of the paper: "Count of semantic units at the complete live boundary". The statements in the
order of the paper. -/
import LTIntRelease.Chapter07.Section03
import LTIntRelease.Chapter07.Section04
import LTIntRelease.Chapter07.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section
universe u
variable {Site X L : Type u} {S : Census Site X L}

/-! ### Proposition 732. Accounting formula and completeness criterion -/

open Classical in
/-- Proposition 732 (Accounting formula and completeness criterion).

`P.count k E` is `N_ζ(k, E)`, and `P.count ⊤ E` is `N_ζ(E)`. Item 2 is the case `k = ⊤` and item 4 the case of a
budget `k` of the same equivalence. In item 3 the first part is the regime of Theorem 718 (the rows are given by a
profile with the setup of Section 7.4 and all groups are admitted), and the second part is the general solvability
of the conditions of Theorem 706. The last part of item 4 is the restriction `|g| ≤ k` through the exact cost. -/
theorem accounting_and_completeness [Fintype L] (P : TrialFamily S) :
    -- 1. the accounting formulas
    (∀ (k : ℕ) (E : Set X),
      P.count k E = ∑ l ∈ (S.variableList E).toFinset, if P.pairCost E l ≤ k then 1 else 0) ∧
    (∀ E : Set X, P.count ⊤ E = ∑ l ∈ (S.variableList E).toFinset, if P.pairCost E l < ⊤ then 1 else 0) ∧
    -- 2. the completeness criterion
    ((∀ E, P.count ⊤ E = (S.variableList E).ncard) ↔
      ∀ y, ∀ l ∈ S.variableList {y}, ∃ p, y ∈ P.donors p ∧ S.label (P.site p) y = l ∧ ∃ g, P.Passes p g) ∧
    -- 3. sufficient and general checks of a profile
    (∀ (p : P.Prof), (∀ {K : Type u} (q : Profile (P.Block p) (P.V p) K (P.B p) (P.T p)), P.rows p = q.rows →
        WorkingSetup q (P.F p) (P.delta p) → P.allowed p = Set.univ →
        ((∃ g, P.Passes p g) ↔ ∃ A ∈ atoms (layers q), localCost q (P.F p) (P.delta p) A < A.card)) ∧
      ∀ g, P.Passes p g ↔ (∀ d ∈ P.delta p, (g ∩ d).Nonempty) ∧
        (∀ r ∈ P.rows p, ∀ H : Finset (P.Block p), H ⊆ differences r.donor r.recipient →
          P.F p r.context (mix H r.donor r.recipient) ≠ some r.target →
          g ∩ differences r.donor r.recipient ≠ H) ∧
        g ∈ P.allowed p ∧ 0 < g.card ∧ g.card < Fintype.card (P.Block p)) ∧
    -- 4. the same with a budget
    ∀ k : ℕ, ((∀ E, P.count k E = (S.variableList E).ncard) ↔
      ∀ y, ∀ l ∈ S.variableList {y}, ∃ p, y ∈ P.donors p ∧ S.label (P.site p) y = l ∧
        ∃ g, P.Passes p g ∧ g.card ≤ k) ∧
      ∀ p, (∃ g, P.Passes p g ∧ g.card ≤ k) ↔ P.profileCost p ≤ k := by
  refine ⟨fun k E => ?_, fun E => ?_, ?_, fun p => ⟨?_, fun g => (exact_selection _ _ _ _ g).1⟩, fun k => ⟨?_, fun p =>
    witness_iff_properCost k⟩⟩
  · refine (TrialFamily.ncard_eq_sum (P.confirmed_subset k E) (P.mem_confirmed_iff k E)).trans
      (sum_congr rfl fun l _ => ?_)
    congr
  · refine (TrialFamily.ncard_eq_sum (P.confirmed_subset ⊤ E) (P.mem_confirmed_top_iff E)).trans
      (sum_congr rfl fun l _ => ?_)
    congr
  · rw [P.count_complete_iff ⊤]
    simp only [le_top, and_true]
  · intro K q hq hs hC
    rw [← (existence_of_proper_group hs).2]
    refine exists_congr fun g => ?_
    unfold TrialFamily.Passes Witness
    rw [hC, hq]
    exact and_congr Iff.rfl (and_iff_right trivial)
  · rw [P.count_complete_iff k]
    simp only [Nat.cast_le]

/-! ### Lemma 733. Monotonicity under refinement of profiles -/

/-- Lemma 733 (Monotonicity under refinement of profiles). `R.family` is `𝒫'`; `k = ⊤` gives the unrestricted
count. -/
theorem monotonicity_under_refinement [Finite L] (P : TrialFamily S) (R : Refinement P) :
    (∀ p' : R.Part, R.family.profileCost p' ≤ P.profileCost (R.parent p')) ∧
    ∀ E : Set X, (∀ l, R.family.pairCost E l ≤ P.pairCost E l) ∧ ∀ k : ℕ∞, P.count k E ≤ R.family.count k E := by
  have h1 : ∀ (p' : R.Part) (g : Finset (P.Block (R.parent p'))), P.Passes (R.parent p') g →
      R.family.Passes p' g := fun p' g hg =>
    restriction_preserves_witness (R.rows_subset p') (R.delta_subset p') (R.allowed_superset p') hg
  have h2 : ∀ p' : R.Part, R.family.profileCost p' ≤ P.profileCost (R.parent p') := fun p' =>
    sInf_le_sInf fun n hn => by
      obtain ⟨g, hg, e⟩ := hn
      exact ⟨g, h1 p' g hg, e⟩
  have h3 : ∀ E l p, P.Presents E l p → ∃ p', R.parent p' = p ∧ R.family.Presents E l p' := by
    rintro E l p ⟨y, hy, hd, hl⟩
    obtain ⟨p', rfl, hp'⟩ := R.donors_cover p y hd
    exact ⟨p', rfl, y, hy, hp', hl⟩
  refine ⟨h2, fun E => ⟨fun l => le_sInf ?_, fun k => Set.ncard_le_ncard ?_ (Set.toFinite _)⟩⟩
  · rintro n ⟨p, hp, rfl⟩
    obtain ⟨p', rfl, hp'⟩ := h3 E l p hp
    exact (sInf_le ⟨p', hp', rfl⟩ : R.family.pairCost E l ≤ R.family.profileCost p').trans (h2 p')
  · rintro l ⟨p, hp, g, hg, hk⟩
    obtain ⟨p', rfl, hp'⟩ := h3 E l p hp
    exact ⟨p', hp', g, h1 p' g hg, hk⟩

/-! ### Proposition 736. Incomplete information -/

/-- Proposition 736 (Incomplete information). `proved p` are the groups of the profile `p` proved to pass, `excluded p`
the groups proved not to pass. The first number is `N⁻`, the third one is `N⁺`; `k = ⊤` means no budget. -/
theorem incomplete_information [Finite L] (P : TrialFamily S) (proved excluded : ∀ p, Set (Finset (P.Block p)))
    (hproved : ∀ p, ∀ g ∈ proved p, P.Passes p g) (hexcluded : ∀ p, ∀ g ∈ excluded p, ¬ P.Passes p g)
    (k : ℕ∞) (E : Set X) :
    {l | ∃ p, P.Presents E l p ∧ ∃ g ∈ proved p, (g.card : ℕ∞) ≤ k}.ncard ≤ P.count k E ∧
    P.count k E ≤ {l | ∃ p, P.Presents E l p ∧ ∃ g ∉ excluded p, (g.card : ℕ∞) ≤ k}.ncard ∧
    {l | ∃ p, P.Presents E l p ∧ ∃ g ∉ excluded p, (g.card : ℕ∞) ≤ k}.ncard ≤ (S.variableList E).ncard := by
  refine ⟨Set.ncard_le_ncard ?_ (Set.toFinite _), Set.ncard_le_ncard ?_ (Set.toFinite _),
    Set.ncard_le_ncard ?_ (Set.toFinite _)⟩
  · rintro l ⟨p, hp, g, hg, hk⟩
    exact ⟨p, hp, g, hproved p g hg, hk⟩
  · rintro l ⟨p, hp, g, hg, hk⟩
    exact ⟨p, hp, g, fun h => hexcluded p g h hg, hk⟩
  · rintro l ⟨p, ⟨y, hy, hd, hl⟩, _⟩
    exact ⟨P.site p, P.two_classes p, y, hy, P.donors_subset p hd, hl⟩

/-! ### Proposition 737. Stability and transfer of the experiment -/

/-- Proposition 737, item 1 (Stability). `c i` are the finite signatures, `z` the obtained answer. In the second part
`ε₁` is the error of the natural answer `y` and `ε₂` the error of the transport. -/
theorem stability_of_recognition {Y : Type*} [PseudoMetricSpace Y] {ι : Type*} (c : ι → Y) {δ : ℝ}
    (hδ : ∀ i j, c i ≠ c j → δ ≤ dist (c i) (c j)) (i : ι) (z : Y) :
    (dist z (c i) < δ / 2 → ∀ j, c j ≠ c i → dist z (c i) < dist z (c j)) ∧
    ∀ (y : Y) (ε₁ ε₂ : ℝ), dist y (c i) ≤ ε₁ → dist z y ≤ ε₂ → ε₁ + ε₂ < δ / 2 →
      dist z (c i) ≤ ε₁ + ε₂ ∧ ∀ j, c j ≠ c i → dist z (c i) < dist z (c j) := by
  have h : dist z (c i) < δ / 2 → ∀ j, c j ≠ c i → dist z (c i) < dist z (c j) := fun h j hj => by
    have h1 := hδ i j hj.symm
    have h2 := dist_triangle_left (c i) (c j) z
    linarith
  refine ⟨h, fun y ε₁ ε₂ h1 h2 h3 => ?_⟩
  have h4 : dist z (c i) ≤ ε₁ + ε₂ := by linarith [dist_triangle z y (c i)]
  exact ⟨h4, h (h4.trans_lt h3)⟩

/-- Proposition 737, item 2 (Transfer of the experiment). `M` transports the blocks of each profile by a permutation
`e`, the values inside the blocks by bijections and the targets by a bijection, together with the reader, the rows,
the family `Δ` and the set `C`. The first part concerns one profile: the trials, the closed masks, the atoms, the
local costs and the least working group; the second one concerns the costs and the counting. -/
theorem transfer_of_the_experiment (P : TrialFamily S) (M : ExperimentTransport P) :
    (∀ {I I' : Type u} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] {V : I → Type u} {V' : I' → Type u}
      {K B T T' : Type u} (e : I ≃ I') (β : ∀ i, V i ≃ V' (e i)) (τ : T ≃ T') (p : Profile I V K B T)
      (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)),
      (∀ g, (groupMap e g).card = g.card ∧
        (Works (readerMap e β τ F) (profileMap e β τ p).rows (groupMap e '' Δ) (groupMap e g) ↔ Works F p.rows Δ g) ∧
        (ClosedMask (layers (profileMap e β τ p)) (groupMap e g) ↔ ClosedMask (layers p) g) ∧
        (groupMap e g ∈ atoms (layers (profileMap e β τ p)) ↔ g ∈ atoms (layers p)) ∧
        localCost (profileMap e β τ p) (readerMap e β τ F) (groupMap e '' Δ) (groupMap e g) = localCost p F Δ g) ∧
      leastWork (profileMap e β τ p) (readerMap e β τ F) (groupMap e '' Δ) = leastWork p F Δ) ∧
    (∀ p g, M.family.Passes p (groupMap (M.e p) g) ↔ P.Passes p g) ∧
    (∀ p, M.family.profileCost p = P.profileCost p) ∧
    ∀ E : Set X, (∀ l, M.family.pairCost E l = P.pairCost E l) ∧ ∀ k : ℕ∞, M.family.count k E = P.count k E := by
  have h1 : ∀ p g, M.family.Passes p (groupMap (M.e p) g) ↔ P.Passes p g := fun p g =>
    witness_transport (M.e p) (M.β p) (M.τ p) (P.F p) (P.rows p) (P.delta p) (P.allowed p) g
  have h2 : ∀ p, M.family.profileCost p = P.profileCost p := fun p =>
    properCost_transport (M.e p) (M.β p) (M.τ p) (P.F p) (P.rows p) (P.delta p) (P.allowed p)
  refine ⟨?_, h1, h2, fun E => ⟨fun l => ?_, fun k => congrArg Set.ncard (Set.ext fun l => ?_)⟩⟩
  · intro I I' _ _ _ _ V V' K B T T' e β τ p F Δ
    refine ⟨fun g => ⟨groupMap_card e g, ?_, closed_transport e β τ p g, atoms_transport e β τ p g,
      localCost_transport e β τ p F Δ g⟩, leastWork_transport e β τ p F Δ⟩
    rw [rows_transport]
    exact works_transport e β τ F p.rows Δ g
  · refine congrArg sInf (Set.ext fun n => exists_congr fun p => and_congr Iff.rfl ?_)
    exact ⟨fun h => h.trans (h2 p), fun h => h.trans (h2 p).symm⟩
  · refine exists_congr fun p => and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨g', hg', hk⟩
      obtain ⟨g, rfl⟩ := groupMap_surjective (M.e p) g'
      exact ⟨g, (h1 p g).1 hg', by rwa [groupMap_card] at hk⟩
    · rintro ⟨g, hg, hk⟩
      exact ⟨groupMap (M.e p) g, (h1 p g).2 hg, by rwa [groupMap_card]⟩

/-! ### Corollary 738. Bound on the number of attainable states -/

/-- Corollary 738 (Bound on the number of attainable states). `Z y` is the complete state at the boundary on the input
`y`, `P i` the signature of the site `i`; by Proposition 679 each signature is a function of the complete state. -/
theorem bound_on_attainable_states {D ι State : Type*} {Sig : ι → Type*} (D' : Set D) (Z : D → State)
    (P : ∀ i, D → Sig i) (hP : ∀ i, ∃ G : State → Sig i, ∀ y ∈ D', P i y = G (Z y)) :
    ((fun y i => P i y) '' D').encard ≤ (Z '' D').encard := by
  choose G hG using hP
  have h : (fun y i => P i y) '' D' = (fun s i => G i s) '' (Z '' D') := by
    rw [Set.image_image]
    exact Set.image_congr fun y hy => funext fun i => hG i y hy
  rw [h]
  exact Set.encard_image_le _ _

end
end LTIntRelease.LTInt.Ch7
