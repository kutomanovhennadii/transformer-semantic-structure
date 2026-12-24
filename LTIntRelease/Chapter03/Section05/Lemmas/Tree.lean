/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): the
prefix tree and the types of its vertices (Lemma 282). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v

/-- Lemma 282, matching of the children. If for every parent `a` and every type `u` the numbers of
the children of `a` of the type `u` in two families coincide, then there is a bijection of the
families that preserves the parent and the type. -/
theorem exists_equiv_of_fiber_card {α β β' : Type u} {κ : Type v} (p : β → α) (p' : β' → α)
    (c : β → κ) (c' : β' → κ)
    (h : ∀ a u, Cardinal.mk {b // p b = a ∧ c b = u} = Cardinal.mk {b // p' b = a ∧ c' b = u}) :
    ∃ e : β ≃ β', (∀ b, p' (e b) = p b) ∧ ∀ b, c' (e b) = c b := by
  classical
  let f : β → α × κ := fun b => (p b, c b)
  let f' : β' → α × κ := fun b => (p' b, c' b)
  have hfib : ∀ y : α × κ, Nonempty ({b // f b = y} ≃ {b // f' b = y}) := by
    intro y
    have e1 : {b // f b = y} ≃ {b // p b = y.1 ∧ c b = y.2} :=
      Equiv.subtypeEquivRight (fun b => by simp [f, Prod.ext_iff])
    have e2 : {b // f' b = y} ≃ {b // p' b = y.1 ∧ c' b = y.2} :=
      Equiv.subtypeEquivRight (fun b => by simp [f', Prod.ext_iff])
    exact ⟨e1.trans ((Cardinal.eq.1 (h y.1 y.2)).some.trans e2.symm)⟩
  let φ : ∀ y, {b // f b = y} ≃ {b // f' b = y} := fun y => (hfib y).some
  let e : β ≃ β' := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv f'))
  have key : ∀ b, f' (e b) = f b := fun b => (φ (f b) ⟨b, rfl⟩).2
  exact ⟨e, fun b => congrArg Prod.fst (key b), fun b => congrArg Prod.snd (key b)⟩

namespace PrefixFormation
variable {X Y : ℕ → Type u} (T T' : PrefixFormation X Y)

/-- The first component of a type is the label. -/
theorem label_eq_of_vtype_eq {k n : ℕ} {z : T.Z n} {z' : T'.Z n}
    (h : T.vtype k n z = T'.vtype k n z') : T.label n z = T'.label n z' := by
  cases k with
  | zero =>
    have h' : (ULift.up (T.label n z) : ULift.{u + 1} _) = ULift.up (T'.label n z') := h
    exact ULift.up.inj h'
  | succ k =>
    have h' : (ULift.up (T.label n z) : ULift.{u + 1} _) = ULift.up (T'.label n z') :=
      congrArg Prod.fst h
    exact ULift.up.inj h'

/-- A bijection of the levels that respects the parents, the formations and the readings
preserves the types of the vertices. -/
theorem vtype_transport (N : ℕ) (C : ∀ n, n ≤ N → T.Z n ≃ T'.Z n)
    (hpar : ∀ n (h : n + 1 ≤ N) (w : T.Z (n + 1)),
      T'.parent n (C (n + 1) h w) = C n (by omega) (T.parent n w))
    (hP : ∀ n (h : n ≤ N) (x : X n), T'.P n x = C n h (T.P n x))
    (hR : ∀ n (h : n ≤ N) (z : T.Z n), T'.R n (C n h z) = T.R n z) :
    ∀ k n (h : n + k ≤ N) (z : T.Z n), T.vtype k n z = T'.vtype k n (C n (by omega) z) := by
  have hlab : ∀ n (h : n ≤ N) (z : T.Z n), T.label n z = T'.label n (C n h z) := by
    intro n h z
    unfold label
    have : T.P n ⁻¹' {z} = T'.P n ⁻¹' {C n h z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hP n h x]
      exact (C n h).apply_eq_iff_eq.symm
    rw [this, hR n h z]
  intro k
  induction k with
  | zero =>
    intro n h z
    show (ULift.up (T.label n z) : ULift.{u + 1} _) = ULift.up (T'.label n (C n (by omega) z))
    rw [hlab n (by omega) z]
  | succ k ih =>
    intro n h z
    have h1 : n + 1 ≤ N := by omega
    show ((ULift.up (T.label n z) : ULift.{u + 1} _), _) = ((ULift.up (T'.label n (C n (by omega) z)) :
      ULift.{u + 1} _), _)
    refine Prod.ext (congrArg ULift.up (hlab n (by omega) z)) ?_
    funext u
    refine Cardinal.mk_congr ?_
    refine Equiv.subtypeEquiv (C (n + 1) h1) (fun w => ?_)
    rw [hpar n h1 w, ih (n + 1) (by omega) w]
    simp only [Equiv.apply_eq_iff_eq]

/-- Lemma 282, one level down: a bijection of the vertices of the length `n` that preserves the types
of height `k + 1` extends to a bijection of the vertices of the length `n + 1` that respects the
parents and preserves the types of height `k`. -/
theorem extend_level {k n : ℕ} (e : T.Z n ≃ T'.Z n)
    (he : ∀ z, T.vtype (k + 1) n z = T'.vtype (k + 1) n (e z)) :
    ∃ e' : T.Z (n + 1) ≃ T'.Z (n + 1), (∀ w, T'.parent n (e' w) = e (T.parent n w)) ∧
      ∀ w, T.vtype k (n + 1) w = T'.vtype k (n + 1) (e' w) := by
  have hcard : ∀ (a : T.Z n) u, Cardinal.mk {b : T.Z (n + 1) // T.parent n b = a ∧ T.vtype k (n + 1) b = u} =
      Cardinal.mk {b : T'.Z (n + 1) // e.symm (T'.parent n b) = a ∧ T'.vtype k (n + 1) b = u} := by
    intro a u
    have h1 := congrFun (congrArg Prod.snd (he a)) u
    refine h1.trans (Cardinal.mk_congr (Equiv.subtypeEquivRight fun b => ?_))
    rw [← e.symm_apply_eq]
  obtain ⟨e', h1, h2⟩ := exists_equiv_of_fiber_card (T.parent n) (fun b => e.symm (T'.parent n b))
    (T.vtype k (n + 1)) (T'.vtype k (n + 1)) hcard
  refine ⟨e', fun w => ?_, fun w => (h2 w).symm⟩
  have := h1 w
  rw [Equiv.symm_apply_eq] at this
  exact this

/-- The chain of bijections of the levels (Lemma 282), as partial data: one step. -/
def chainStep (N n : ℕ) :
    Option (T.Z n ≃ T'.Z n) → Option (T.Z (n + 1) ≃ T'.Z (n + 1))
  | none => none
  | some e => by
    classical
    exact if h : ∃ e' : T.Z (n + 1) ≃ T'.Z (n + 1), (∀ w, T'.parent n (e' w) = e (T.parent n w)) ∧
        ∀ w, T.vtype (N - (n + 1)) (n + 1) w = T'.vtype (N - (n + 1)) (n + 1) (e' w)
      then some h.choose else none

/-- The chain of bijections of the levels (Lemma 282): the root, then level by level. -/
def chain (N : ℕ) : (n : ℕ) → Option (T.Z n ≃ T'.Z n)
  | 0 => some (@Equiv.ofUnique (T.Z 0) (T'.Z 0) T.root T'.root)
  | n + 1 => chainStep T T' N n (chain N n)

theorem chain_spec (N : ℕ) (hroot : T.vtype N 0 T.rootVertex = T'.vtype N 0 T'.rootVertex) :
    ∀ n, n ≤ N → ∃ e, chain T T' N n = some e ∧ ∀ z, T.vtype (N - n) n z = T'.vtype (N - n) n (e z) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨@Equiv.ofUnique (T.Z 0) (T'.Z 0) T.root T'.root, rfl, fun z => ?_⟩
    haveI := T.root
    haveI := T'.root
    have hz : z = T.rootVertex := Subsingleton.elim _ _
    have hz' : (@Equiv.ofUnique (T.Z 0) (T'.Z 0) T.root T'.root) z = T'.rootVertex :=
      Subsingleton.elim _ _
    rw [hz', hz]
    simpa using hroot
  | succ n ih =>
    intro hn
    obtain ⟨e, he, hvt⟩ := ih (by omega)
    have hk : N - n = (N - (n + 1)) + 1 := by omega
    rw [hk] at hvt
    obtain ⟨e', h1, h2⟩ := extend_level T T' e hvt
    have hex : ∃ e' : T.Z (n + 1) ≃ T'.Z (n + 1), (∀ w, T'.parent n (e' w) = e (T.parent n w)) ∧
        ∀ w, T.vtype (N - (n + 1)) (n + 1) w = T'.vtype (N - (n + 1)) (n + 1) (e' w) := ⟨e', h1, h2⟩
    refine ⟨hex.choose, ?_, hex.choose_spec.2⟩
    show chainStep T T' N n (chain T T' N n) = _
    rw [he]
    simp only [chainStep]
    rw [dif_pos hex]

theorem chain_parent (N n : ℕ) (e : T.Z n ≃ T'.Z n) (e' : T.Z (n + 1) ≃ T'.Z (n + 1))
    (h : chain T T' N n = some e) (h' : chain T T' N (n + 1) = some e') :
    ∀ w, T'.parent n (e' w) = e (T.parent n w) := by
  have h2 : chain T T' N (n + 1) = chainStep T T' N n (chain T T' N n) := rfl
  rw [h] at h2
  rw [h2] at h'
  simp only [chainStep] at h'
  split_ifs at h' with hex
  · have : hex.choose = e' := Option.some.inj h'
    rw [← this]
    exact hex.choose_spec.1

/-- A bijection that preserves the types of vertices respects the formation and the reading. -/
theorem formation_of_vtype {k n : ℕ} (e : T.Z n ≃ T'.Z n)
    (he : ∀ z, T.vtype k n z = T'.vtype k n (e z)) :
    (∀ x : X n, T'.P n x = e (T.P n x)) ∧ ∀ z, T'.R n (e z) = T.R n z := by
  have hl : ∀ z, T.label n z = T'.label n (e z) := fun z => label_eq_of_vtype_eq T T' (he z)
  constructor
  · intro x
    have h1 := (Sigma.mk.inj (hl (T.P n x))).2
    have h2 : T.P n ⁻¹' {T.P n x} = T'.P n ⁻¹' {e (T.P n x)} := congrArg Prod.fst (eq_of_heq h1)
    have hx : x ∈ T.P n ⁻¹' {T.P n x} := rfl
    rw [h2] at hx
    exact hx
  · intro z
    have h1 := (Sigma.mk.inj (hl z)).2
    exact (congrArg Prod.snd (eq_of_heq h1)).symm

/-- Lemma 282: the whole statement (see `two_sided_prefix_tree` in `Section05.lean`). -/
theorem vtype_root_iff (N : ℕ) :
    T.vtype N 0 T.rootVertex = T'.vtype N 0 T'.rootVertex ↔
      ∃ C : ∀ n, n ≤ N → T.Z n ≃ T'.Z n,
        (∀ n (h : n + 1 ≤ N) (w : T.Z (n + 1)),
          T'.parent n (C (n + 1) h w) = C n (by omega) (T.parent n w)) ∧
        (∀ n (h : n ≤ N) (x : X n), T'.P n x = C n h (T.P n x)) ∧
        (∀ n (h : n ≤ N) (z : T.Z n), T'.R n (C n h z) = T.R n z) := by
  constructor
  · intro hroot
    have hs := chain_spec T T' N hroot
    choose e he1 he2 using hs
    refine ⟨e, ?_, ?_, ?_⟩
    · intro n h w
      exact chain_parent T T' N n (e n (by omega)) (e (n + 1) h) (he1 n (by omega))
        (he1 (n + 1) h) w
    · intro n h x
      exact (formation_of_vtype T T' (e n h) (he2 n h)).1 x
    · intro n h z
      exact (formation_of_vtype T T' (e n h) (he2 n h)).2 z
  · rintro ⟨C, hpar, hP, hR⟩
    have h := vtype_transport T T' N C hpar hP hR N 0 (by omega) T.rootVertex
    haveI := T'.root
    have hz : C 0 (by omega) T.rootVertex = T'.rootVertex := Subsingleton.elim _ _
    rw [hz] at h
    exact h

end PrefixFormation

end

end LTIntRelease.LTInt.Ch3
