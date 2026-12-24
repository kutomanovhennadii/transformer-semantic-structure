/- Helper lemmas of Section 4.3: descent of a partial operation (346) and composition along a
typed computation graph (347). -/
import LTIntRelease.Chapter04.Section03.Definitions
import LTIntRelease.Chapter04.Core.OperationalFactor
import LTIntRelease.Chapter04.Core.FunctionalCompletion

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u

/-! ### Theorem 346 -/

theorem saturated_iff_isSome {C P Y : Type*} (Q : C → P) (F : C → Option Y) :
    Saturated Q {x | (F x).isSome} ↔ ∀ a b, Q a = Q b → (F a).isSome = (F b).isSome := by
  constructor
  · intro h a b hab
    rw [Bool.eq_iff_iff]
    exact ⟨fun ha => h a ha b hab, fun hb => h b hb a hab.symm⟩
  · intro h x hx x' hxx'
    show (F x').isSome = true
    rw [← h x x' hxx']
    exact hx

theorem partial_descent_iff {C P Y T : Type*} (Q : C → P) (F : C → Option Y) (r : Y → T) :
    (∃! f : Set.range Q → Option T, IsInduced (Set.rangeFactorization Q) F r f) ↔
      (Saturated Q {x | (F x).isSome} ∧
        ∀ x x' y y', Q x = Q x' → F x = some y → F x' = some y' → r y = r y') := by
  have key := P03.operationalPartial_descend (Set.rangeFactorization Q) F r
    Set.surjective_onto_range
  rw [saturated_iff_isSome]
  have e : ∀ a b : C, Set.rangeFactorization Q a = Set.rangeFactorization Q b ↔ Q a = Q b :=
    fun a b => by simp [Set.rangeFactorization]
  simp only [e] at key
  exact key.symm

theorem induced_dom_im {C P Y T : Type*} (Q : C → P) (F : C → Option Y) (r : Y → T)
    (f : Set.range Q → Option T) (hf : IsInduced (Set.rangeFactorization Q) F r f) :
    {s | (f s).isSome} = {s | ∃ x, (F x).isSome ∧ Q x = s.1} ∧
      {t | ∃ s, f s = some t} = {t | ∃ x y, F x = some y ∧ r y = t} := by
  have hm : ∀ o : Option Y, (Option.map r o).isSome = o.isSome := fun o => by cases o <;> rfl
  constructor
  · ext ⟨s, x, rfl⟩
    show (f (Set.rangeFactorization Q x)).isSome = true ↔ _
    rw [hf x, hm]
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨x', hx', hq⟩
      have h1 := hf x'
      have e : Set.rangeFactorization Q x' = Set.rangeFactorization Q x := Subtype.ext hq
      rw [e, hf x] at h1
      have := congrArg Option.isSome h1
      rw [hm, hm] at this
      rw [this]
      exact hx'
  · ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨s, x, rfl⟩, hs⟩
      have h := hf x
      change f (Set.rangeFactorization Q x) = _ at h
      have hs' : f (Set.rangeFactorization Q x) = some t := hs
      rw [h] at hs'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs'
      exact ⟨x, y, hy, rfl⟩
    · rintro ⟨x, y, hy, rfl⟩
      refine ⟨Set.rangeFactorization Q x, ?_⟩
      rw [hf x, hy]
      rfl

/-! ### Theorem 347: the computation along a graph -/

section Graph
variable {n : ℕ} (sh : Shape n)

theorem allSome_eq_some {J : Type*} {A : J → Type*} (v : ∀ j, Option (A j)) (a : ∀ j, A j) :
    allSome v = some a ↔ ∀ j, v j = some (a j) := by
  classical
  unfold allSome
  constructor
  · intro h
    split_ifs at h with hs
    · intro j
      have ha : (fun j => (v j).get (hs j)) = a := Option.some.inj h
      rw [← ha]
      exact (Option.some_get (hs j)).symm
  · intro h
    have hs : ∀ j, (v j).isSome := fun j => by rw [h j]; rfl
    rw [dif_pos hs]
    congr 1
    funext j
    exact Option.some.inj ((Option.some_get (hs j)).trans (h j))

theorem allSome_map {J : Type*} {A B : J → Type*} (c : ∀ j, A j → B j) (v : ∀ j, Option (A j)) :
    allSome (fun j => (v j).map (c j)) = (allSome v).map (fun a j => c j (a j)) := by
  cases h : allSome v with
  | none =>
    cases h' : allSome (fun j => (v j).map (c j)) with
    | none => rfl
    | some b =>
      exfalso
      have hb := (allSome_eq_some _ b).1 h'
      have hs : ∀ j, (v j).isSome := fun j => by
        have := hb j
        cases hv : v j with
        | none => rw [hv] at this; simp at this
        | some _ => rfl
      have : (allSome v).isSome := by
        classical
        unfold allSome
        rw [dif_pos hs]
        rfl
      rw [h] at this
      simp at this
  | some a =>
    have ha := (allSome_eq_some _ a).1 h
    show allSome (fun j => (v j).map (c j)) = some (fun j => c j (a j))
    rw [allSome_eq_some]
    intro j
    rw [ha j]
    rfl

theorem Shape.eval_eq {X : Fin n → Type u}
    (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k)) (inp : ∀ k, X k) (k : Fin n) :
    sh.eval op inp k = if sh.arity k = 0 then some (inp k) else
      (allSome (fun j => sh.eval op inp (sh.parent k j))).bind (op k) := by
  rw [Shape.eval]

theorem Shape.eval_congr {X : Fin n → Type u}
    (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k)) (inp inp' : ∀ k, X k)
    (h : ∀ k, sh.arity k = 0 → inp k = inp' k) (k : Fin n) :
    sh.eval op inp k = sh.eval op inp' k := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    rw [sh.eval_eq, sh.eval_eq]
    by_cases hk : sh.arity k = 0
    · rw [if_pos hk, if_pos hk, h k hk]
    · have e : (fun j => sh.eval op inp (sh.parent k j)) =
          fun j => sh.eval op inp' (sh.parent k j) :=
        funext fun j => ih _ (sh.parent_lt k j)
      rw [if_neg hk, if_neg hk, e]

variable {X S : Fin n → Type u} (q : ∀ k, X k → S k)
  (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k))
  (f : ∀ k, (∀ j, S (sh.parent k j)) → Option (S k))
  (C : ∀ k, Set (∀ j, X (sh.parent k j)))
  (hf : ∀ k, 0 < sh.arity k →
    IsInduced (fun a : C k => fun j => q _ (a.1 j)) (fun a : C k => op k a.1) (q k) (f k))
include hf

/-- Item 1 of Theorem 347. -/
theorem graph_eval_class (inp : ∀ k, X k) (hadm : sh.Admissible op C inp) :
    ∀ k y, sh.eval op inp k = some y →
      sh.eval f (fun k => q k (inp k)) k = some (q k y) := by
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    intro y hy
    rw [sh.eval_eq] at hy ⊢
    by_cases hk : sh.arity k = 0
    · rw [if_pos hk] at hy ⊢
      rw [Option.some.inj hy]
    · rw [if_neg hk] at hy ⊢
      obtain ⟨a, ha, hy'⟩ := Option.bind_eq_some.1 hy
      have hv := (allSome_eq_some _ a).1 ha
      have hmem : a ∈ C k := hadm k (Nat.pos_of_ne_zero hk) a hv
      have hs : allSome (fun j => sh.eval f (fun k => q k (inp k)) (sh.parent k j)) =
          some (fun j => q _ (a j)) :=
        (allSome_eq_some _ _).2 (fun j => ih _ (sh.parent_lt k j) (a j) (hv j))
      rw [hs]
      show f k (fun j => q _ (a j)) = some (q k y)
      have h2 : f k (fun j => q _ (a j)) = (op k a).map (q k) :=
        hf k (Nat.pos_of_ne_zero hk) ⟨a, hmem⟩
      rw [h2, hy']
      rfl

/-- Item 2 of Theorem 347: definedness. -/
theorem graph_eval_isSome (inp : ∀ k, X k) (hadm : sh.Admissible op C inp) (k : Fin n) :
    (sh.eval op inp k).isSome ↔ (sh.eval f (fun k => q k (inp k)) k).isSome := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    rw [graph_eval_class sh q op f C hf inp hadm k y hy]
    rfl
  · induction k using WellFoundedLT.induction with
    | _ k ih =>
      intro h
      rw [sh.eval_eq] at h ⊢
      by_cases hk : sh.arity k = 0
      · rw [if_pos hk]
        rfl
      · rw [if_neg hk] at h ⊢
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨s, hs, hfs⟩ := Option.bind_eq_some.1 hc
        have hsj := (allSome_eq_some _ s).1 hs
        have hsome : ∀ j, (sh.eval op inp (sh.parent k j)).isSome := fun j =>
          ih _ (sh.parent_lt k j) (by rw [hsj j]; rfl)
        let a : ∀ j, X (sh.parent k j) := fun j => (sh.eval op inp (sh.parent k j)).get (hsome j)
        have hv : ∀ j, sh.eval op inp (sh.parent k j) = some (a j) := fun j =>
          (Option.some_get (hsome j)).symm
        have hmem : a ∈ C k := hadm k (Nat.pos_of_ne_zero hk) a hv
        have hsa : s = fun j => q _ (a j) := by
          funext j
          have h1 := graph_eval_class sh q op f C hf inp hadm _ _ (hv j)
          exact Option.some.inj ((hsj j).symm.trans h1)
        have h2 : f k (fun j => q _ (a j)) = (op k a).map (q k) :=
          hf k (Nat.pos_of_ne_zero hk) ⟨a, hmem⟩
        rw [hsa, h2] at hfs
        have hop : (op k a).isSome := by
          cases hh : op k a with
          | none =>
            rw [hh] at hfs
            simp at hfs
          | some _ => rfl
        rw [(allSome_eq_some _ a).2 hv]
        exact hop

/-- Item 2 of Theorem 347: the domain of the composite on the classes. -/
theorem graph_eval_cover
    (hcov : ∀ s : ∀ k, S k,
      ∃ inp, sh.Admissible op C inp ∧ ∀ k, sh.arity k = 0 → q k (inp k) = s k)
    (s : ∀ k, S k) (k : Fin n) (h : (sh.eval f s k).isSome) :
    ∃ inp, sh.Admissible op C inp ∧ (∀ k, sh.arity k = 0 → q k (inp k) = s k) ∧
      (sh.eval op inp k).isSome := by
  obtain ⟨inp, hadm, hq⟩ := hcov s
  refine ⟨inp, hadm, hq, ?_⟩
  rw [graph_eval_isSome sh q op f C hf inp hadm k]
  rw [sh.eval_congr f (fun k => q k (inp k)) s hq k]
  exact h

end Graph

/-! ### Theorem 347, Items 3-4: the boundaries -/

theorem common_setoid_mono {D J B B' : Type*} (I : D → J) (Z : D → B) (Z' : D → B')
    (h : ∀ a b, Z a = Z b → Z' a = Z' b) :
    P03.operationalCommonSetoid I Z ≤ P03.operationalCommonSetoid I Z' := by
  unfold P03.operationalCommonSetoid
  exact sup_le_sup_left (fun a b hab => h a b hab) _

theorem natural_surjection {D J B B' : Type*} (I : D → J) (Z : D → B) (Z' : D → B')
    (h : ∀ a b, Z a = Z b → Z' a = Z' b) :
    ∃ g : Quotient (P03.operationalCommonSetoid I Z) → Quotient (P03.operationalCommonSetoid I Z'),
      Function.Surjective g ∧
        ∀ d, g (P03.operationalCommon I Z d) = P03.operationalCommon I Z' d := by
  refine ⟨Quotient.map' id (fun a b hab => common_setoid_mono I Z Z' h hab), ?_, fun d => rfl⟩
  intro x
  induction x using Quotient.inductionOn with
  | _ d => exact ⟨Quotient.mk _ d, rfl⟩

theorem fiberAlgebra_le {D X Y : Type*} (x : D → X) (y : D → Y)
    (h : ∀ a b, y a = y b → x a = x b) : P03.fiberAlgebra x ≤ P03.fiberAlgebra y := by
  intro f hf a b hab
  exact hf a b (h a b hab)

/-! ### Theorem 347, Item 5: transport -/

section Transport
variable {n : ℕ} (sh : Shape n) {X X' : Fin n → Type u}

theorem eval_transport (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k))
    (op' : ∀ k, (∀ j, X' (sh.parent k j)) → Option (X' k)) (c : ∀ k, X k ≃ X' k)
    (hop : ∀ k a, op' k (fun j => c _ (a j)) = (op k a).map (c k))
    (inp : ∀ k, X k) (k : Fin n) :
    sh.eval op' (fun k => c k (inp k)) k = (sh.eval op inp k).map (c k) := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    rw [sh.eval_eq, sh.eval_eq]
    by_cases hk : sh.arity k = 0
    · rw [if_pos hk, if_pos hk]
      rfl
    · rw [if_neg hk, if_neg hk]
      have e : (fun j => sh.eval op' (fun k => c k (inp k)) (sh.parent k j)) =
          fun j => (sh.eval op inp (sh.parent k j)).map (c _) :=
        funext fun j => ih _ (sh.parent_lt k j)
      rw [e, allSome_map]
      cases allSome (fun j => sh.eval op inp (sh.parent k j)) with
      | none => rfl
      | some a =>
        show op' k (fun j => c _ (a j)) = (op k a).map (c k)
        exact hop k a

theorem admissible_transport (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k))
    (op' : ∀ k, (∀ j, X' (sh.parent k j)) → Option (X' k)) (c : ∀ k, X k ≃ X' k)
    (hop : ∀ k a, op' k (fun j => c _ (a j)) = (op k a).map (c k))
    (C : ∀ k, Set (∀ j, X (sh.parent k j))) (C' : ∀ k, Set (∀ j, X' (sh.parent k j)))
    (hC : ∀ k a, (fun j => c _ (a j)) ∈ C' k ↔ a ∈ C k) (inp : ∀ k, X k) :
    sh.Admissible op' C' (fun k => c k (inp k)) ↔ sh.Admissible op C inp := by
  have ev := eval_transport sh op op' c hop inp
  constructor
  · intro h k hk a ha
    rw [← hC]
    apply h k hk
    intro j
    rw [ev, ha j]
    rfl
  · intro h k hk a' ha'
    have ha : ∀ j, sh.eval op inp (sh.parent k j) = some ((c _).symm (a' j)) := by
      intro j
      have := ha' j
      rw [ev] at this
      cases hv : sh.eval op inp (sh.parent k j) with
      | none => rw [hv] at this; simp at this
      | some y =>
        rw [hv] at this
        have hy : c _ y = a' j := Option.some.inj this
        rw [← hy]
        simp
    have hm := h k hk _ ha
    have e : a' = fun j => c _ ((c _).symm (a' j)) := by
      funext j
      simp
    rw [e]
    exact (hC k _).2 hm

theorem induced_transport {S S' : Fin n → Type u} (q : ∀ k, X k → S k) (q' : ∀ k, X' k → S' k)
    (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k))
    (op' : ∀ k, (∀ j, X' (sh.parent k j)) → Option (X' k))
    (f : ∀ k, (∀ j, S (sh.parent k j)) → Option (S k))
    (C : ∀ k, Set (∀ j, X (sh.parent k j))) (C' : ∀ k, Set (∀ j, X' (sh.parent k j)))
    (cX : ∀ k, X k ≃ X' k) (cS : ∀ k, S k ≃ S' k)
    (hq : ∀ k x, q' k (cX k x) = cS k (q k x))
    (hop : ∀ k a, op' k (fun j => cX _ (a j)) = (op k a).map (cX k))
    (hC : ∀ k a, (fun j => cX _ (a j)) ∈ C' k ↔ a ∈ C k) (k : Fin n)
    (hf : IsInduced (fun a : C k => fun j => q _ (a.1 j)) (fun a : C k => op k a.1) (q k) (f k)) :
    IsInduced (fun a : C' k => fun j => q' _ (a.1 j)) (fun a : C' k => op' k a.1) (q' k)
      (fun s => (f k (fun j => (cS _).symm (s j))).map (cS k)) := by
  rintro ⟨a', ha'⟩
  let a : ∀ j, X (sh.parent k j) := fun j => (cX _).symm (a' j)
  have e : a' = fun j => cX _ (a j) := by
    funext j
    simp [a]
  have hmem : a ∈ C k := (hC k a).1 (e ▸ ha')
  have h2 : f k (fun j => q _ (a j)) = (op k a).map (q k) := hf ⟨a, hmem⟩
  show (f k (fun j => (cS _).symm (q' _ (a' j)))).map (cS k) = (op' k a').map (q' k)
  have e1 : (fun j => (cS (sh.parent k j)).symm (q' _ (a' j))) = fun j => q _ (a j) := by
    funext j
    simp only [a]
    rw [Equiv.symm_apply_eq, ← hq]
    simp
  rw [e1, h2]
  have e2 : op' k a' = (op k a).map (cX k) := by
    rw [e]
    exact hop k a
  rw [e2]
  cases op k a with
  | none => rfl
  | some y => simp [hq]

theorem class_transport {S S' : Fin n → Type u}
    (f : ∀ k, (∀ j, S (sh.parent k j)) → Option (S k)) (cS : ∀ k, S k ≃ S' k)
    (s : ∀ k, S k) (k : Fin n) :
    sh.eval (fun k s => (f k (fun j => (cS _).symm (s j))).map (cS k))
        (fun k => cS k (s k)) k = (sh.eval f s k).map (cS k) := by
  apply eval_transport sh f _ cS _ s k
  intro k a
  simp

end Transport

theorem common_setoid_forward {D D' J J' B B' : Type*} (I : D → J) (I' : D' → J')
    (Z : D → B) (Z' : D' → B') (a : D → D') (i : J → J') (z : B → B')
    (hI : ∀ d, I' (a d) = i (I d)) (hZ : ∀ d, Z' (a d) = z (Z d)) (x y : D)
    (h : (P03.operationalCommonSetoid I Z).r x y) :
    (P03.operationalCommonSetoid I' Z').r (a x) (a y) := by
  have hle : P03.operationalCommonSetoid I Z ≤
      Setoid.comap a (P03.operationalCommonSetoid I' Z') := by
    unfold P03.operationalCommonSetoid
    apply sup_le
    · intro u v huv
      have hu : I u = I v := huv
      have : I' (a u) = I' (a v) := by rw [hI, hI, hu]
      exact le_sup_left (a := Setoid.ker I') (b := Setoid.ker Z') this
    · intro u v huv
      have hu : Z u = Z v := huv
      have : Z' (a u) = Z' (a v) := by rw [hZ, hZ, hu]
      exact le_sup_right (a := Setoid.ker I') (b := Setoid.ker Z') this
  exact hle h

theorem common_setoid_transport {D D' J J' B B' : Type*} (I : D → J) (I' : D' → J')
    (Z : D → B) (Z' : D' → B') (a : D ≃ D') (i : J ≃ J') (z : B ≃ B')
    (hI : ∀ d, I' (a d) = i (I d)) (hZ : ∀ d, Z' (a d) = z (Z d)) (x y : D) :
    (P03.operationalCommonSetoid I Z).r x y ↔
      (P03.operationalCommonSetoid I' Z').r (a x) (a y) := by
  refine ⟨common_setoid_forward I I' Z Z' a i z hI hZ x y, fun h => ?_⟩
  have hI' : ∀ d, I (a.symm d) = i.symm (I' d) := by
    intro d
    have := hI (a.symm d)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simp
  have hZ' : ∀ d, Z (a.symm d) = z.symm (Z' d) := by
    intro d
    have := hZ (a.symm d)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simp
  have := common_setoid_forward I' I Z' Z a.symm i.symm z.symm hI' hZ' (a x) (a y) h
  simpa using this

end
end LTIntRelease.LTInt.Ch4
