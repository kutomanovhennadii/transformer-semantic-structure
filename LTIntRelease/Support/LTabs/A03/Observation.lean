/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A03.Position
import LTIntRelease.Support.Literature.Basic

namespace LTIntRelease.LTabs.A03
open Function
open scoped BigOperators
noncomputable section

def Distinguishes {P Y I : Type*} (e : P → Y) (label : P → I) : Prop :=
  ∀ p q, e p = e q → label p = label q

theorem distinguishes_iff_decoder {P Y I : Type*} (e : P → Y) (label : P → I) :
    Distinguishes e label ↔ ∃ D : Set.range e → I, ∀ p, D ⟨e p,⟨p,rfl⟩⟩ = label p := by
  classical
  constructor
  · intro h
    refine ⟨fun y => label (Classical.choose y.property),?_⟩
    intro p
    exact h _ _ (Classical.choose_spec (show ∃ q, e q = e p from ⟨p,rfl⟩))
  · rintro ⟨D,hD⟩ p q h
    have hh : (⟨e p,⟨p,rfl⟩⟩ : Set.range e) = ⟨e q,⟨q,rfl⟩⟩ := Subtype.ext h
    rw [← hD p,← hD q,hh]

theorem distinguishes_id_iff {P Y : Type*} (e : P → Y) :
    Distinguishes e id ↔ Injective e := by
  constructor
  · intro h p q hpq; exact h p q hpq
  · intro h p q hpq; exact h hpq

theorem label_images_disjoint {P Y I : Type*} (e : P → Y) (label : P → I) :
    Distinguishes e label ↔ ∀ a b, a ≠ b →
      Disjoint (e '' {p | label p = a}) (e '' {p | label p = b}) := by
  constructor
  · intro h a b hab
    apply Set.disjoint_left.mpr
    rintro y ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    exact hab (hp.symm.trans ((h q p he).symm.trans hq))
  · intro h p q he
    by_contra hn
    exact Set.disjoint_left.mp (h (label p) (label q) hn)
      ⟨p,rfl,rfl⟩ ⟨q,rfl,he.symm⟩

theorem collision_persists {P Y Z : Type*} (e : P → Y) (f : Y → Z)
    (p q : P) (h : e p = e q) : f (e p) = f (e q) := congrArg f h

theorem joint_collision_iff {P Y Z : Type*} (e : P → Y) (g : P → Z)
    (p q : P) (h : e p = e q) :
    (e p,g p) = (e q,g q) ↔ g p = g q := by simp [h]

section Gap
variable {P Y : Type*} [Fintype P] [DecidableEq P] [MetricSpace Y]
def pairs : Finset (P × P) := Finset.univ.filter (fun pq => pq.1 ≠ pq.2)

theorem pairs_nonempty (h : ∃ p q : P, p ≠ q) : (pairs : Finset (P × P)).Nonempty := by
  obtain ⟨p,q,hpq⟩ := h
  exact ⟨(p,q),by simp [pairs,hpq]⟩

def observationGap (e : P → Y) (h : (pairs : Finset (P × P)).Nonempty) : ℝ :=
  ((pairs : Finset (P × P)).image (fun pq => dist (e pq.1) (e pq.2))).min'
    (h.image _)

theorem gap_le_dist (e : P → Y) (h : (pairs : Finset (P × P)).Nonempty)
    (p q : P) (hn : p ≠ q) : observationGap e h ≤ dist (e p) (e q) := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(p,q),by simp [pairs,hn],rfl⟩

theorem gap_pos (e : P → Y) (h : (pairs : Finset (P × P)).Nonempty)
    (he : Injective e) : 0 < observationGap e h := by
  have hm := Finset.min'_mem ((pairs : Finset (P × P)).image
    (fun pq => dist (e pq.1) (e pq.2))) (h.image _)
  obtain ⟨⟨p,q⟩,hpq,heq⟩ := Finset.mem_image.mp hm
  have hp : p ≠ q := by simpa [pairs] using hpq
  rw [observationGap,← heq]
  exact dist_pos.mpr (fun h => hp (he h))

theorem nearest_exists (e : P → Y) [Nonempty P] (y : Y) :
    ∃ p : P, ∀ q : P, dist y (e p) ≤ dist y (e q) := by
  let s := Finset.univ.image (fun p : P => dist y (e p))
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  exact ⟨p,fun q => hp ▸ Finset.min'_le s _ (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩)⟩

theorem gap_unique_nearest (e : P → Y) (h : (pairs : Finset (P × P)).Nonempty)
    (p : P) (y : Y) (hy : 2 * dist y (e p) < observationGap e h) :
    ∀ q ≠ p, dist y (e p) < dist y (e q) := by
  intro q hq
  have ht := dist_triangle (e p) y (e q)
  rw [dist_comm (e p) y] at ht
  linarith [gap_le_dist e h p q (Ne.symm hq)]

theorem gap_nearest_decodes (e : P → Y) (h : (pairs : Finset (P × P)).Nonempty)
    (p : P) (y : Y) (D : Y → P)
    (hD : ∀ z q, dist z (e (D z)) ≤ dist z (e q))
    (hy : 2 * dist y (e p) < observationGap e h) : D y = p := by
  by_contra hn
  exact (not_lt_of_ge (hD y p)) (gap_unique_nearest e h p y hy (D y) hn)

end Gap

theorem zero_score_collision (q k : ℝ) : (0:ℝ)*q = 0*k := by ring

theorem path_absent {n : ℕ} {E : ℕ → Fin n → Type*} {Θ : Type*}
    (R : ℕ → Fin n → Fin n → Prop)
    (f : LTIntRelease.LTabs.A01.ParamStep (fun l => LTIntRelease.LTabs.A01.State (E l)) Θ)
    (U : (l : ℕ) → Set (LTIntRelease.LTabs.A01.State (E l) × Θ)) (L : ℕ)
    (hf : ∀ l < L, LTIntRelease.LTabs.A01.DependsOnOn (R l) (U l) (f l))
    (x y : LTIntRelease.LTabs.A01.State (E 0) × Θ)
    (hx : x ∈ LTIntRelease.LTabs.A01.runDomain f U L)
    (hy : y ∈ LTIntRelease.LTabs.A01.runDomain f U L) (hp : x.2 = y.2)
    (i j : Fin n) (hn : ¬ LTIntRelease.LTabs.A01.reach R L i j)
    (he : ∀ k, k ≠ j → x.1 k = y.1 k) :
    (LTIntRelease.LTabs.A01.runOn f L x).1 i = (LTIntRelease.LTabs.A01.runOn f L y).1 i :=
  LTIntRelease.LTabs.A01.no_path_no_dependence _ _ _
    (LTIntRelease.LTabs.A01.depends_run_finite R f U L hf) x y hx hy hp i j hn he

theorem allowed_path_not_effect : (fun x : ℝ => x-x) 1 = (fun x : ℝ => x-x) 2 := by norm_num
theorem residual_can_distinguish : ((0:ℝ),(1:ℝ)) ≠ (0,2) := by intro h; have h' := congrArg Prod.snd h; norm_num at h'

end
end LTIntRelease.LTabs.A03
