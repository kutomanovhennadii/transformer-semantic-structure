/- Lemmas for Section 1.6: comparison of two laws of finite records through the stepwise
differences of their kernels. Helpers for Propositions 92 and 93. The records `Fin n → A` are
identified with the iterated products `Path A n` of the shared tree vocabulary, and the existing
chain rules for paths are transferred. -/
import LTIntRelease.Chapter01.Section06.Lemmas.Records
import LTIntRelease.Support.LTabs.A10.Compare
import LTIntRelease.Support.LTabs.A10.Accumulation

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.Literature.ModernCausal
open LTIntRelease.Literature.ModernCausal.Stochastic hiding Path
open LTIntRelease.Literature.ModernCausal.S61
open scoped BigOperators
noncomputable section

universe u v

/-- The record `y : Fin n → A` as an iterated pair. -/
def toPath {A : Type u} : (n : ℕ) → (Fin n → A) → Stochastic.Path.{u, v} A n
  | 0, _ => PUnit.unit
  | n + 1, y => (y 0, toPath n (fun i => y i.succ))

/-- The iterated pair as a record `Fin n → A`. -/
def ofPath {A : Type u} : (n : ℕ) → Stochastic.Path.{u, v} A n → (Fin n → A)
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cons x.1 (ofPath n x.2)

theorem ofPath_toPath {A : Type u} : ∀ (n : ℕ) (y : Fin n → A),
    ofPath n (toPath.{u, v} n y) = y
  | 0, y => by funext i; exact i.elim0
  | n + 1, y => by
    show Fin.cons (y 0) (ofPath n (toPath.{u, v} n (fun i => y i.succ))) = y
    rw [ofPath_toPath n]
    exact Fin.cons_self_tail y

theorem toPath_ofPath {A : Type u} : ∀ (n : ℕ) (x : Stochastic.Path.{u, v} A n),
    toPath n (ofPath n x) = x
  | 0, x => rfl
  | n + 1, x => by
    show ((Fin.cons x.1 (ofPath n x.2) : Fin (n + 1) → A) 0,
      toPath n (fun i => (Fin.cons x.1 (ofPath n x.2) : Fin (n + 1) → A) i.succ)) = x
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [show (fun i => ofPath n x.2 i) = ofPath n x.2 from rfl, toPath_ofPath n x.2]
    rfl

def pathEquiv (A : Type u) (n : ℕ) : (Fin n → A) ≃ Stochastic.Path.{u, v} A n where
  toFun := toPath n
  invFun := ofPath n
  left_inv := ofPath_toPath n
  right_inv := toPath_ofPath n

theorem pathList_toPath {A : Type u} : ∀ (n : ℕ) (y : Fin n → A),
    LTIntRelease.LTabs.A10.pathList n (toPath.{u, v} n y) = List.ofFn y
  | 0, y => by simp [LTIntRelease.LTabs.A10.pathList]
  | n + 1, y => by
    rw [List.ofFn_succ]
    show y 0 :: LTIntRelease.LTabs.A10.pathList n (toPath.{u, v} n (fun i => y i.succ)) = _
    rw [pathList_toPath n]

theorem recordMass_eq_pathMass {A : Type u} (k : List A → A → ℝ) (n : ℕ) (y : Fin n → A) :
    recordMass k y = pathMass.{u, v} k n [] (toPath n y) := by
  rw [LTIntRelease.LTabs.A10.pathMass_histMass, pathList_toPath, recordMass_eq_histMass]

section Transfer
variable {A : Type u} [Fintype A]

/-- The total variation of the laws of records is the total variation of the corresponding
laws of paths. -/
theorem tvDist_record_eq (k l : List A → A → ℝ) (n : ℕ) [Fintype (Stochastic.Path.{u, v} A n)] :
    tvDist (fun y : Fin n → A => recordMass k y) (fun y : Fin n → A => recordMass l y) =
      LTIntRelease.LTabs.A10.tv (pathMass.{u, v} k n []) (pathMass.{u, v} l n []) := by
  unfold tvDist LTIntRelease.LTabs.A10.tv
  rw [← Equiv.sum_comp (pathEquiv.{u, v} A n)]
  simp only [pathEquiv, Equiv.coe_fn_mk, recordMass_eq_pathMass.{u, v}]
  ring

theorem recordMass_congr (k k' : List A → A → ℝ) (n : ℕ)
    (hn : ∀ g : List A, g.length < n → k g = k' g) (y : Fin n → A) :
    recordMass k y = recordMass k' y := by
  unfold recordMass
  apply Finset.prod_congr rfl
  intro i _
  have : (recordHistory y i).length = i := by
    simp [recordHistory, List.length_take, List.length_ofFn, min_eq_left i.2.le]
  rw [hn _ (by rw [this]; exact i.2)]

/-- The kernel `k` on the histories shorter than `T` and the kernel `l` on the others. -/
def spliceKernel (T : ℕ) (k l : List A → A → ℝ) : List A → A → ℝ :=
  fun h => if h.length < T then k h else l h

theorem splice_normalized (T : ℕ) (k l : List A → A → ℝ)
    (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    (hl : ∀ h, (∀ a, 0 ≤ l h a) ∧ ∑ a, l h a = 1) (h : List A) :
    (∀ a, 0 ≤ spliceKernel T k l h a) ∧ ∑ a, spliceKernel T k l h a = 1 := by
  unfold spliceKernel
  by_cases hh : h.length < T
  · simpa [hh] using hk h
  · simpa [hh] using hl h

theorem tv_self {A : Type*} [Fintype A] (p : A → ℝ) :
    LTIntRelease.LTabs.A10.tv p p = 0 := by
  unfold LTIntRelease.LTabs.A10.tv
  simp

theorem tvDist_eq_tv {A : Type*} [Fintype A] (p q : A → ℝ) :
    tvDist p q = LTIntRelease.LTabs.A10.tv p q := by
  unfold tvDist LTIntRelease.LTabs.A10.tv
  ring

theorem relEntropy_eq_divergence {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : KL.SameSupport p q) :
    relEntropy p q = ((KL.divergence p q : ℝ) : EReal) := by
  classical
  unfold relEntropy
  rw [if_neg]
  · congr 1
    unfold KL.divergence
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : p a = 0
    · simp [KL.term, h]
    · have : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm h)
      simp [KL.term, h, this]
  · rintro ⟨a, ha, hq⟩
    exact (ne_of_gt ha) ((hs a).2 hq)

theorem divergence_record_eq (k l : List A → A → ℝ) (n : ℕ) [Fintype (Stochastic.Path.{u, v} A n)] :
    KL.divergence (fun y : Fin n → A => recordMass k y) (fun y : Fin n → A => recordMass l y) =
      KL.divergence (pathMass.{u, v} k n []) (pathMass.{u, v} l n []) := by
  unfold KL.divergence
  rw [← Equiv.sum_comp (pathEquiv.{u, v} A n)]
  simp only [pathEquiv, Equiv.coe_fn_mk, recordMass_eq_pathMass.{u, v}]

theorem sameSupport_record (k l : List A → A → ℝ) (hs : KLTree.KernelSupport k l) (n : ℕ) :
    KL.SameSupport (fun y : Fin n → A => recordMass k y) (fun y : Fin n → A => recordMass l y) := by
  intro y
  have := KLTree.path_support k l hs n [] (toPath.{u, u} n y)
  simpa [recordMass_eq_pathMass.{u, u}] using this

end Transfer

end
end LTIntRelease.LTInt.Ch1
