/- Language and semantic patterns.
In the paper: Sections 2.7, 2.10, 8.1.
Related paper statements: Definition 140, Remark 142, Proposition 143, Proposition 144,
  Theorem 145, Definition 146, Theorem 147, Proposition 148, Definition 149, Corollary 180,
  Proposition 741. -/
import LTIntRelease.Chapter02.Core.Observation

/-!
# Chapter 2 of the paper: graded congruence and finite systems of contexts

Formalization of the statements of the paper listed in the header.
Contexts, observations and strict totalization are taken from the adopted formalization `P01.Observation`.
-/

namespace LTIntRelease.LTInt.P01R
open LTIntRelease.LTInt.P01
noncomputable section
universe u v w t

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ## Contexts with depth -/

/- Paper: Definition 140 "Elementary context, depth, and k-equivalence" (Section 2.7). -/
/-- A context of depth `n`: a composition of `n` elementary contexts. -/
inductive IsContextN (S : Signature.{u,v,w} Q C) :
    (q r : Q) → (Option (C q) → Option (C r)) → ℕ → Prop
  | ident (q) : IsContextN S q q id 0
  | cons {r s} (f : S.Op r) (a : ∀ i, C (S.arg f i))
      (j : Fin (S.arity f)) (D : Option (C r) → Option (C s)) (n : ℕ)
      (hD : IsContextN S r s D n) :
      IsContextN S (S.arg f j) s (D ∘ frame S f a j) (n + 1)

variable (S : Signature.{u,v,w} Q C) (O : ∀ q, C q → Y q)

theorem isContextN_isContext {q r} {D : Option (C q) → Option (C r)} {n : ℕ}
    (h : IsContextN S q r D n) : IsContext S q r D := by
  induction h with
  | ident q => exact .ident q
  | cons f a j D n hD ih => exact .cons f a j D ih

/- Paper: Remark 142 "Contexts as compositions of elementary ones" (Section 2.7). -/
theorem isContext_depth {q r} {D : Option (C q) → Option (C r)}
    (h : IsContext S q r D) : ∃ n, IsContextN S q r D n := by
  induction h with
  | ident q => exact ⟨0, .ident q⟩
  | cons f a j D hD ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .cons f a j D n hn⟩

/-- An elementary context as a context of depth 1. -/
theorem frame_isContextN {r} (f : S.Op r) (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f)) :
    IsContextN S (S.arg f j) r (frame S f a j) 1 := by
  have h := IsContextN.cons f a j id 0 (IsContextN.ident (S := S) r)
  simpa using h

/-- Composition of contexts adds depths. -/
theorem isContextN_comp {q t s} {E : Option (C q) → Option (C t)} {k : ℕ}
    (hE : IsContextN S q t E k) {D : Option (C t) → Option (C s)} {m : ℕ}
    (hD : IsContextN S t s D m) : IsContextN S q s (D ∘ E) (m + k) := by
  induction hE generalizing m with
  | ident q => simpa using hD
  | cons f a j E' k hE' ih =>
    have h := ih hD
    exact .cons f a j (D ∘ E') (m + k) h

/-- A composition of contexts is a context. -/
theorem isContext_comp {q t s} {E : Option (C q) → Option (C t)} (hE : IsContext S q t E)
    {D : Option (C t) → Option (C s)} (hD : IsContext S t s D) : IsContext S q s (D ∘ E) := by
  obtain ⟨k, hk⟩ := isContext_depth S hE
  obtain ⟨m, hm⟩ := isContext_depth S hD
  exact isContextN_isContext S (isContextN_comp S hk hm)

/- Paper: Remark 142 "Contexts as compositions of elementary ones" (Section 2.7). -/
theorem isContextN_strict {q r} {D : Option (C q) → Option (C r)} {n : ℕ}
    (h : IsContextN S q r D n) : D none = none :=
  context_strict S (isContextN_isContext S h)

/-! ## Graded equivalence -/

/- Paper: Definition 140 "Elementary context, depth, and k-equivalence" (Section 2.7). -/
/-- Coincidence of observations in all contexts of depth at most `n` (the right-hand side of the characterization by depth). -/
def Graded (n : ℕ) (q : Q) (x y : Option (C q)) : Prop :=
  ∀ r D m, m ≤ n → IsContextN S q r D m → (D x).map (O r) = (D y).map (O r)

/- Paper: Definition 140 "Elementary context, depth, and k-equivalence" (Section 2.7). -/
/-- Recursive definition. Elementary contexts with input `q` are contexts of depth 1. -/
def GradedRec : ℕ → ∀ q, Option (C q) → Option (C q) → Prop
  | 0, q, x, y => x.map (O q) = y.map (O q)
  | n + 1, q, x, y => GradedRec n q x y ∧
      ∀ t (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
        GradedRec n t (E x) (E y)

theorem graded_mono {n m : ℕ} (h : m ≤ n) {q} {x y : Option (C q)}
    (hg : Graded S O n q x y) : Graded S O m q x y :=
  fun r D k hk hD => hg r D k (hk.trans h) hD

theorem graded_refl (n q) (x : Option (C q)) : Graded S O n q x x := fun _ _ _ _ _ => rfl

theorem graded_symm {n q} {x y : Option (C q)} (h : Graded S O n q x y) :
    Graded S O n q y x := fun r D m hm hD => (h r D m hm hD).symm

theorem graded_trans {n q} {x y z : Option (C q)} (h : Graded S O n q x y)
    (h' : Graded S O n q y z) : Graded S O n q x z :=
  fun r D m hm hD => (h r D m hm hD).trans (h' r D m hm hD)

theorem graded_zero_iff {q} (x y : Option (C q)) :
    Graded S O 0 q x y ↔ x.map (O q) = y.map (O q) := by
  constructor
  · intro h
    exact h q id 0 le_rfl (.ident q)
  · intro h r D m hm hD
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    cases hD
    simpa using h

/-- Transfer through an elementary context with the loss of one grade. -/
theorem graded_succ_elem {n q t} {E : Option (C q) → Option (C t)}
    (hE : IsContextN S q t E 1) {x y : Option (C q)} (h : Graded S O (n + 1) q x y) :
    Graded S O n t (E x) (E y) := by
  intro r D m hm hD
  have hc := isContextN_comp S hE hD
  exact h r (D ∘ E) (m + 1) (by omega) hc

/- Paper: Remark 142 "Contexts as compositions of elementary ones" (Section 2.7). -/
/-- Decomposition of a context of depth `m+1`: an elementary context at the hole and a context of depth `m`. -/
theorem isContextN_succ_inv {q s} {D : Option (C q) → Option (C s)} {m : ℕ}
    (h : IsContextN S q s D (m + 1)) :
    ∃ (t : Q) (E : Option (C q) → Option (C t)) (D' : Option (C t) → Option (C s)),
      IsContextN S q t E 1 ∧ IsContextN S t s D' m ∧ D = D' ∘ E := by
  cases h with
  | cons f a j D' n hD' =>
    exact ⟨_, frame S f a j, D', frame_isContextN S f a j, hD', rfl⟩

/- Paper: Proposition 143 "Characterization by depth" (Section 2.7). -/
/-- Graded equation: `≈^{n+1}` is `≈^n` together with transfer through elementary contexts. -/
theorem graded_succ_iff (n : ℕ) {q} (x y : Option (C q)) :
    Graded S O (n + 1) q x y ↔ Graded S O n q x y ∧
      ∀ t (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
        Graded S O n t (E x) (E y) := by
  constructor
  · intro h
    exact ⟨graded_mono S O (Nat.le_succ n) h, fun t E hE => graded_succ_elem S O hE h⟩
  · rintro ⟨h0, h1⟩ r D m hm hD
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact h0 r D m (by omega) hD
    · have hm' : m = n + 1 := le_antisymm hm hge
      subst hm'
      obtain ⟨t, E, D', hE, hD', rfl⟩ := isContextN_succ_inv S hD
      exact h1 t E hE r D' n le_rfl hD'

/- Paper: Proposition 143 "Characterization by depth" (Section 2.7). -/
/-- The recursive definition coincides with the characterization by depth. -/
theorem gradedRec_iff_graded (n : ℕ) : ∀ q (x y : Option (C q)),
    GradedRec S O n q x y ↔ Graded S O n q x y := by
  induction n with
  | zero => intro q x y; exact (graded_zero_iff S O x y).symm
  | succ n ih =>
    intro q x y
    rw [graded_succ_iff]
    simp only [GradedRec, ih]

/- Paper: Proposition 143 "Characterization by depth" (Section 2.7). -/
/-- Second statement: contextual equivalence is the intersection of the graded ones. -/
theorem contextEquiv_iff_forall_graded {q} (x y : Option (C q)) :
    ContextEquiv S O q x y ↔ ∀ n, Graded S O n q x y := by
  constructor
  · intro h n r D m _ hD
    exact h r D (isContextN_isContext S hD)
  · intro h r D hD
    obtain ⟨n, hn⟩ := isContext_depth S hD
    exact h n r D n le_rfl hn

/-! ## Graded congruence -/

theorem frame_some {r} (f : S.Op r) (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f))
    (x : C (S.arg f j)) : frame S f a j (some x) = S.run f (replaceArg a j x) := rfl

/- Paper: Proposition 144 "Transfer of k-equivalence" (Section 2.7). -/
/-- Equivalence of grade `n+1` of the arguments gives equivalence of grade `n` of the results
(values in the extended carrier; definedness coincides by `graded_defined`). -/
theorem graded_congr {n : ℕ} {q} (f : S.Op q) (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, Graded S O (n + 1) (S.arg f i) (some (a i)) (some (b i))) :
    Graded S O n q (S.run f a) (S.run f b) := by
  classical
  have step : ∀ J : Finset (Fin (S.arity f)),
      Graded S O n q (S.run f a) (S.run f (mixedArgs J a b)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have he : mixedArgs (∅ : Finset (Fin (S.arity f))) a b = a := by
        funext i; simp [mixedArgs]
      rw [he]
      exact graded_refl S O n q _
    | @insert j J hj ih =>
      let m := mixedArgs J a b
      have h1 : replaceArg m j (a j) = m := by
        funext i
        by_cases hi : j = i
        · subst i; simp [m, replaceArg, mixedArgs, hj]
        · exact replaceArg_other m j i (a j) hi
      have h2 : replaceArg m j (b j) = mixedArgs (insert j J) a b := by
        funext i
        by_cases hi : j = i
        · subst i; simp [replaceArg, mixedArgs]
        · rw [replaceArg_other m j i (b j) hi]
          simp [m, mixedArgs, hi, Ne.symm hi]
      have hs := graded_succ_elem S O (frame_isContextN S f m j) (h j)
      rw [frame_some, frame_some, h1, h2] at hs
      exact graded_trans S O ih hs
  have hu : mixedArgs (Finset.univ : Finset (Fin (S.arity f))) a b = b := by
    funext i; simp [mixedArgs]
  simpa only [hu] using step Finset.univ

/- Paper: Proposition 144 "Transfer of k-equivalence" (Section 2.7). -/
/-- Definedness coincides for equivalent elements of any grade. -/
theorem graded_defined {n q} {x y : Option (C q)} (h : Graded S O n q x y) :
    x.isSome = y.isSome := by
  have h0 := (graded_zero_iff S O x y).mp (graded_mono S O (Nat.zero_le n) h)
  cases x <;> cases y <;> simp_all

/- Paper: Remark 142 "Contexts as compositions of elementary ones" (Section 2.7). -/
/-- The element `⊥` is equivalent only to itself. -/
theorem graded_none_some {n q} (b : C q) : ¬ Graded S O n q none (some b) := by
  intro h
  have := graded_defined S O h
  simp at this

/- Paper: Proposition 144 "Transfer of k-equivalence" (Section 2.7);
   Proposition 741 "The first map" (Section 8.1). -/
/-- First statement: the values of a constructor are simultaneously defined. -/
theorem graded_congr_defined {n : ℕ} {q} (f : S.Op q) (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, Graded S O (n + 1) (S.arg f i) (some (a i)) (some (b i))) :
    (S.run f a).isSome = (S.run f b).isSome :=
  graded_defined S O (graded_congr S O f a b h)

/-! ## Stabilization (items 1–2) -/

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
/-- Item 1. -/
theorem graded_succ_le (n : ℕ) {q} {x y : Option (C q)} (h : Graded S O (n + 1) q x y) :
    Graded S O n q x y := graded_mono S O (Nat.le_succ n) h

/-- Stability of grade `n` on extended carriers. -/
def StableAt (n : ℕ) : Prop := ∀ q (x y : Option (C q)), Graded S O (n + 1) q x y ↔ Graded S O n q x y

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
/-- Item 2: after stabilization all subsequent grades coincide and equal `≈`. -/
theorem stable_forever {n : ℕ} (hs : StableAt S O n) :
    ∀ k q (x y : Option (C q)), Graded S O (n + k) q x y ↔ Graded S O n q x y := by
  intro k
  induction k with
  | zero => intro q x y; simp
  | succ k ih =>
    intro q x y
    have e : n + (k + 1) = (n + k) + 1 := by omega
    rw [e, graded_succ_iff]
    constructor
    · rintro ⟨h0, -⟩
      exact (ih q x y).mp h0
    · intro h
      have h1 := (hs q x y).mpr h
      rw [graded_succ_iff] at h1
      refine ⟨(ih q x y).mpr h, fun t E hE => (ih t (E x) (E y)).mpr (h1.2 t E hE)⟩

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
theorem stable_contextEquiv {n : ℕ} (hs : StableAt S O n) {q} (x y : Option (C q)) :
    ContextEquiv S O q x y ↔ Graded S O n q x y := by
  rw [contextEquiv_iff_forall_graded]
  constructor
  · intro h; exact h n
  · intro h k
    rcases le_total k n with hk | hk
    · exact graded_mono S O hk h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact (stable_forever S O hs d q x y).mpr h

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
/-- Stability suffices to check on the original carriers: the class of `⊥` is a singleton. -/
theorem stableAt_of_some {n : ℕ}
    (h : ∀ q (a b : C q), Graded S O n q (some a) (some b) → Graded S O (n + 1) q (some a) (some b)) :
    StableAt S O n := by
  intro q x y
  refine ⟨graded_succ_le S O n, fun hg => ?_⟩
  cases x with
  | none =>
    cases y with
    | none => exact graded_refl S O _ q none
    | some b => exact absurd hg (graded_none_some S O b)
  | some a =>
    cases y with
    | none => exact absurd (graded_symm S O hg) (graded_none_some S O a)
    | some b => exact h q a b hg

/-! ## Depth bound (item 3) -/

/-- Classes of grade `n` on the original carrier of type `q`. -/
def gradedSetoid (n : ℕ) (q : Q) : Setoid (C q) where
  r a b := Graded S O n q (some a) (some b)
  iseqv := ⟨fun a => graded_refl S O n q (some a), fun h => graded_symm S O h,
    fun h h' => graded_trans S O h h'⟩

/-- The number of classes on a finite set does not decrease under refinement. -/
theorem card_quot_le_of_le {α : Type*} [Finite α] {s s' : Setoid α} (h : ∀ a b, s' a b → s a b) :
    Nat.card (Quotient s) ≤ Nat.card (Quotient s') := by
  classical
  let g : Quotient s' → Quotient s := Quotient.map id (fun a b hab => h a b hab)
  have hg : Function.Surjective g := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => exact ⟨Quotient.mk _ a, rfl⟩
  exact Nat.card_le_card_of_surjective g hg

/-- A strict refinement strictly increases the number of classes. -/
theorem card_quot_lt_of_lt {α : Type*} [Finite α] {s s' : Setoid α} (h : ∀ a b, s' a b → s a b)
    {a b : α} (hab : s a b) (hn : ¬ s' a b) :
    Nat.card (Quotient s) < Nat.card (Quotient s') := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  haveI : Fintype (Quotient s) := Fintype.ofFinite _
  haveI : Fintype (Quotient s') := Fintype.ofFinite _
  let g : Quotient s' → Quotient s := Quotient.map id (fun a b hab => h a b hab)
  have hg : Function.Surjective g := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => exact ⟨Quotient.mk _ a, rfl⟩
  have hni : ¬ Function.Injective g := by
    intro hinj
    have he : g (Quotient.mk s' a) = g (Quotient.mk s' b) := by
      show Quotient.mk s a = Quotient.mk s b
      exact Quotient.sound hab
    exact hn (Quotient.exact (hinj he))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective g hg hni

theorem card_quot_le_card {α : Type*} [Finite α] (s : Setoid α) :
    Nat.card (Quotient s) ≤ Nat.card α :=
  Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := s))

section Finite
variable [Fintype Q] [∀ q, Finite (C q)]

/-- Total number of classes of grade `n` over all types. -/
def kappa (n : ℕ) : ℕ := ∑ q, Nat.card (Quotient (gradedSetoid S O n q))

/-- Total number of original elements `n`. -/
def totalCard : ℕ := ∑ q, Nat.card (C q)

/-- Total number of observation values `n₀`. -/
def totalObs : ℕ := ∑ q, Nat.card (Set.range (O q))

omit [∀ q, Finite (C q)] in
theorem kappa_zero : kappa S O 0 = totalObs O := by
  unfold kappa totalObs
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hs : gradedSetoid S O 0 q = Setoid.ker (O q) := by
    ext a b
    show Graded S O 0 q (some a) (some b) ↔ O q a = O q b
    rw [graded_zero_iff]
    simp
  rw [hs]
  exact Nat.card_congr (Setoid.quotientKerEquivRange (O q))

theorem kappa_le_total (n : ℕ) : kappa S O n ≤ totalCard (C := C) := by
  unfold kappa totalCard
  exact Finset.sum_le_sum (fun q _ => card_quot_le_card _)

theorem kappa_mono (n : ℕ) : kappa S O n ≤ kappa S O (n + 1) := by
  unfold kappa
  exact Finset.sum_le_sum (fun q _ => card_quot_le_of_le (fun a b h => graded_succ_le S O n h))

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
theorem kappa_strict {n : ℕ} (hn : ¬ StableAt S O n) : kappa S O n + 1 ≤ kappa S O (n + 1) := by
  classical
  have hex : ∃ q, ∃ a b : C q, Graded S O n q (some a) (some b) ∧
      ¬ Graded S O (n + 1) q (some a) (some b) := by
    by_contra hne
    push_neg at hne
    exact hn (stableAt_of_some S O hne)
  obtain ⟨q0, a, b, hab, hnab⟩ := hex
  unfold kappa
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun q => Nat.card (Quotient (gradedSetoid S O n q)))
    (g := fun q => Nat.card (Quotient (gradedSetoid S O (n + 1) q)))
    (fun q _ => card_quot_le_of_le (fun a b h => graded_succ_le S O n h))
    ⟨q0, Finset.mem_univ _, card_quot_lt_of_lt (s := gradedSetoid S O n q0)
      (s' := gradedSetoid S O (n + 1) q0) (fun a b h => graded_succ_le S O n h) hab hnab⟩
  exact hlt

theorem kappa_lower (n : ℕ) (hn : ∀ k < n, ¬ StableAt S O k) : totalObs O + n ≤ kappa S O n := by
  induction n with
  | zero => simp [kappa_zero]
  | succ n ih =>
    have h1 := ih (fun k hk => hn k (by omega))
    have h2 := kappa_strict S O (hn n (by omega))
    omega

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
/-- Item 3: on finite carriers `≈ = ≈^{n − n₀}`. -/
theorem contextEquiv_iff_graded_bound {q} (x y : Option (C q)) :
    ContextEquiv S O q x y ↔ Graded S O (totalCard (C := C) - totalObs O) q x y := by
  classical
  have hex : ∃ k ≤ totalCard (C := C) - totalObs O, StableAt S O k := by
    by_contra hne
    push_neg at hne
    have hle0 : totalObs O ≤ totalCard (C := C) := by
      rw [← kappa_zero S O]; exact kappa_le_total S O 0
    have hl := kappa_lower S O (totalCard (C := C) - totalObs O + 1)
      (fun k hk => hne k (by omega))
    have hu := kappa_le_total S O (totalCard (C := C) - totalObs O + 1)
    omega
  obtain ⟨k, hk, hs⟩ := hex
  rw [stable_contextEquiv S O hs]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  rw [hd]
  exact (stable_forever S O hs d q x y).symm

end Finite

/-! ## Finite sufficiency criterion -/

/- Paper: Definition 146 "System of contexts and its equivalence" (Section 2.7). -/
/-- A system of contexts: it contains the identity contexts and consists of contexts. -/
structure ContextSystem (S : Signature.{u,v,w} Q C) where
  K : ∀ q r, (Option (C q) → Option (C r)) → Prop
  is_ctx : ∀ q r D, K q r D → IsContext S q r D
  has_id : ∀ q, K q q id

/- Paper: Definition 146 "System of contexts and its equivalence" (Section 2.7);
   Corollary 180 "Invariance of the composition of masses on the quotient" (Section 2.10). -/
/-- Equivalence of a system of contexts on the extended carrier. -/
def KEquiv (K : ContextSystem S) (q : Q) (x y : Option (C q)) : Prop :=
  ∀ r D, K.K q r D → (D x).map (O r) = (D y).map (O r)

theorem kEquiv_of_contextEquiv (K : ContextSystem S) {q} {x y : Option (C q)}
    (h : ContextEquiv S O q x y) : KEquiv S O K q x y :=
  fun r D hD => h r D (K.is_ctx q r D hD)

theorem kEquiv_none_some (K : ContextSystem S) {q} (b : C q) : ¬ KEquiv S O K q none (some b) := by
  intro h
  have := h q id (K.has_id q)
  simp at this

/- Paper: Theorem 147 "Finite criterion of sufficiency of a system of contexts" (Section 2.7);
   Corollary 180 "Invariance of the composition of masses on the quotient" (Section 2.10). -/
/-- A system is sufficient if and only if its equivalence
is preserved by every elementary context. -/
theorem sufficient_iff_elementary (K : ContextSystem S) :
    (∀ q (a b : C q), KEquiv S O K q (some a) (some b) ↔ ContextEquiv S O q (some a) (some b)) ↔
    (∀ q t (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
      ∀ a b : C q, KEquiv S O K q (some a) (some b) →
        KEquiv S O K t (E (some a)) (E (some b))) := by
  constructor
  · intro hs q t E hE a b hab
    have hc := (hs q a b).mp hab
    apply kEquiv_of_contextEquiv
    intro r D hD
    exact hc r (D ∘ E) (isContext_comp S (isContextN_isContext S hE) hD)
  · intro he q a b
    -- transfer of the equivalence of the system through any context
    have elem : ∀ q t (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
        ∀ x y : Option (C q), KEquiv S O K q x y → KEquiv S O K t (E x) (E y) := by
      intro q t E hE x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact fun r D _ => rfl
        | some b => exact absurd hxy (kEquiv_none_some S O K b)
      | some a =>
        cases y with
        | none =>
          exact absurd (fun r D hD => (hxy r D hD).symm) (kEquiv_none_some S O K a)
        | some b => exact he q t E hE a b hxy
    have all : ∀ q r (D : Option (C q) → Option (C r)), IsContext S q r D →
        ∀ x y : Option (C q), KEquiv S O K q x y → KEquiv S O K r (D x) (D y) := by
      intro q r D hD
      induction hD with
      | ident q => exact fun x y h => h
      | cons f a j D hD ih =>
        intro x y h
        exact ih _ _ (elem _ _ _ (frame_isContextN S f a j) x y h)
    constructor
    · intro hab r D hD
      exact all q r D hD _ _ hab r id (K.has_id r)
    · exact kEquiv_of_contextEquiv S O K

/-- The system of compositions of at most `N` elementary contexts. -/
def boundedSystem (N : ℕ) : ContextSystem S where
  K q r D := ∃ m ≤ N, IsContextN S q r D m
  is_ctx q r D h := by
    obtain ⟨m, -, hm⟩ := h
    exact isContextN_isContext S hm
  has_id q := ⟨0, Nat.zero_le _, .ident q⟩

/- Paper: Theorem 147 "Finite criterion of sufficiency of a system of contexts" (Section 2.7). -/
theorem kEquiv_bounded_iff (N : ℕ) {q} (x y : Option (C q)) :
    KEquiv S O (boundedSystem S N) q x y ↔ Graded S O N q x y := by
  constructor
  · intro h r D m hm hD
    exact h r D ⟨m, hm, hD⟩
  · rintro h r D ⟨m, hm, hD⟩
    exact h r D m hm hD

section Finite2
variable [Fintype Q] [∀ q, Finite (C q)]

/- Paper: Theorem 147 "Finite criterion of sufficiency of a system of contexts" (Section 2.7). -/
/-- Last statement: compositions of at most `n − n₀` elementary
contexts form a sufficient system. -/
theorem boundedSystem_sufficient (q : Q) (a b : C q) :
    KEquiv S O (boundedSystem S (totalCard (C := C) - totalObs O)) q (some a) (some b) ↔
      ContextEquiv S O q (some a) (some b) := by
  rw [kEquiv_bounded_iff, contextEquiv_iff_graded_bound]

omit [Fintype Q] in
/- Paper: Theorem 147 "Finite criterion of sufficiency of a system of contexts" (Section 2.7). -/
/-- Finiteness of this system: contexts as maps of finite extended carriers. -/
theorem boundedSystem_finite (N : ℕ) (q r : Q) :
    Set.Finite {D : Option (C q) → Option (C r) | (boundedSystem S N).K q r D} := by
  classical
  haveI := Fintype.ofFinite (C q)
  haveI := Fintype.ofFinite (C r)
  haveI : Finite (Option (C q) → Option (C r)) := Pi.finite
  exact Set.finite_univ.subset (Set.subset_univ _)

end Finite2

/-! ## Finite separating subsystem -/

/-- A context with input `q` together with its output type. -/
def Ctx (q : Q) : Type _ := Σ r, {D : Option (C q) → Option (C r) // IsContext S q r D}

/-- Observation at the output of a context. -/
def Ctx.obs {q} (c : Ctx S q) (x : Option (C q)) : Option (Y c.1) := (c.2.1 x).map (O c.1)

/-- The identity context. -/
def Ctx.ident (q : Q) : Ctx S q := ⟨q, id, .ident q⟩

theorem ctx_obs_eq_of_equiv {q} (c : Ctx S q) {a b : C q}
    (h : ContextEquiv S O q (some a) (some b)) : Ctx.obs S O c (some a) = Ctx.obs S O c (some b) :=
  h c.1 c.2.1 c.2.2

open Classical in
/-- The subsystem: the identity context and the contexts chosen for pairs of classes. -/
def sepSystem {q} (X : Finset (C q))
    (sep : Finset (Quotient (contextEquiv_setoid S O q)) → Ctx S q) : Finset (Ctx S q) :=
  insert (Ctx.ident S q) (((X.image (Quotient.mk _)).powersetCard 2).image sep)

open Classical in
/- Paper: Proposition 148 "Finite separating subsystem" (Section 2.7). -/
/-- Bound on the number of contexts. -/
theorem sepSystem_card {q} (X : Finset (C q))
    (sep : Finset (Quotient (contextEquiv_setoid S O q)) → Ctx S q) :
    (sepSystem S O X sep).card ≤
      1 + (X.image (Quotient.mk (contextEquiv_setoid S O q))).card *
        ((X.image (Quotient.mk (contextEquiv_setoid S O q))).card - 1) / 2 := by
  unfold sepSystem
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (X.image (Quotient.mk (contextEquiv_setoid S O q))).powersetCard 2)
    (f := sep)
  rw [Finset.card_powersetCard, Nat.choose_two_right] at h1
  omega

open Classical in
/- Paper: Proposition 148 "Finite separating subsystem" (Section 2.7). -/
/-- Separation: on `X` the subsystem distinguishes exactly the classes of contextual equivalence. -/
theorem sepSystem_separates {q} (X : Finset (C q))
    (sep : Finset (Quotient (contextEquiv_setoid S O q)) → Ctx S q)
    (hsep : ∀ p ∈ (X.image (Quotient.mk (contextEquiv_setoid S O q))).powersetCard 2,
      ∃ x ∈ X, ∃ y ∈ X, Quotient.mk _ x ∈ p ∧ Quotient.mk _ y ∈ p ∧
        Quotient.mk (contextEquiv_setoid S O q) x ≠ Quotient.mk _ y ∧
        Ctx.obs S O (sep p) (some x) ≠ Ctx.obs S O (sep p) (some y))
    {x y : C q} (hx : x ∈ X) (hy : y ∈ X) :
    ContextEquiv S O q (some x) (some y) ↔
      ∀ c ∈ sepSystem S O X sep, Ctx.obs S O c (some x) = Ctx.obs S O c (some y) := by
  constructor
  · intro h c _
    exact ctx_obs_eq_of_equiv S O c h
  · intro hall
    by_contra hne
    set mk := Quotient.mk (contextEquiv_setoid S O q) with hmk
    have hxy : mk x ≠ mk y := fun he => hne (Quotient.exact he)
    have hp : ({mk x, mk y} : Finset _) ∈ (X.image mk).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hxy⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Finset.mem_image_of_mem _ hx
      · rw [Finset.mem_singleton.mp hc]; exact Finset.mem_image_of_mem _ hy
    obtain ⟨x', hx', y', hy', hx'p, hy'p, hne', hobs⟩ := hsep _ hp
    have hin : sep {mk x, mk y} ∈ sepSystem S O X sep :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
    have hagree := hall _ hin
    have eqv : ∀ {u v : C q}, mk u = mk v →
        Ctx.obs S O (sep {mk x, mk y}) (some u) = Ctx.obs S O (sep {mk x, mk y}) (some v) :=
      fun he => ctx_obs_eq_of_equiv S O _ (Quotient.exact he)
    rcases Finset.mem_insert.mp hx'p with h1 | h1 <;>
      rcases Finset.mem_insert.mp hy'p with h2 | h2
    · exact hne' (h1.trans h2.symm)
    · rw [Finset.mem_singleton] at h2
      exact hobs ((eqv h1).trans (hagree.trans (eqv h2).symm))
    · rw [Finset.mem_singleton] at h1
      exact hobs ((eqv h1).trans (hagree.symm.trans (eqv h2).symm))
    · rw [Finset.mem_singleton] at h1 h2
      exact hne' (h1.trans h2.symm)

/-! ## Signature of an element -/

/- Paper: Definition 149 "Quotient structure of language and its covered part" (Section 2.7). -/
/-- Signature of an element: observations in all contexts of the system. -/
def signature (K : ContextSystem S) {q} (a : C q) :
    ∀ c : {c : Σ r, (Option (C q) → Option (C r)) // K.K q c.1 c.2}, Option (Y c.1.1) :=
  fun c => (c.1.2 (some a)).map (O c.1.1)

/- Paper: Proposition 148 "Finite separating subsystem" (Section 2.7). -/
theorem signature_eq_iff_kEquiv (K : ContextSystem S) {q} (a b : C q) :
    signature S O K a = signature S O K b ↔ KEquiv S O K q (some a) (some b) := by
  constructor
  · intro h r D hD
    exact congrFun h ⟨⟨r, D⟩, hD⟩
  · intro h
    funext c
    exact h c.1.1 c.1.2 c.2

/- Paper: Proposition 148 "Finite separating subsystem" (Section 2.7);
   Definition 149 "Quotient structure of language and its covered part" (Section 2.7). -/
/-- For a sufficient system, equality of signatures is contextual equivalence. -/
theorem signature_eq_iff (K : ContextSystem S)
    (hK : ∀ q (a b : C q), KEquiv S O K q (some a) (some b) ↔ ContextEquiv S O q (some a) (some b))
    {q} (a b : C q) :
    signature S O K a = signature S O K b ↔ ContextEquiv S O q (some a) (some b) := by
  rw [signature_eq_iff_kEquiv]
  exact hK q a b

end

end LTIntRelease.LTInt.P01R
