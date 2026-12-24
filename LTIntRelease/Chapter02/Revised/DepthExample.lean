/- Language and semantic patterns.
In the paper: Section 2.7.
Related paper statements: Theorem 145. -/
import LTIntRelease.Chapter02.Revised.Graded

/- Sharpness of the finite-depth bound. One type, carrier {0,…,n−1}, constant observation and a single operation s(i) = i+1 undefined at n−1. Then ≈^{n−2} ≠ ≈^{n−1} = ≈. -/

namespace LTIntRelease.LTInt.P01R

open LTIntRelease.LTInt.P01

noncomputable section

namespace DepthExample

/- Partial successor on {0,…,n−1}. -/

def succ? {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

/- Strict totalization of the successor. -/

def step {n : ℕ} (x : Option (Fin n)) : Option (Fin n) := x.bind succ?

/- The one-type algebra with one unary operation used for sharpness of the depth bound. -/

def sig (n : ℕ) : Signature Unit (fun _ => Fin n) where
  Op _ := Unit
  arity := fun _ => 1
  arg := fun _ _ => ()
  run := fun _ a => succ? (a ⟨0, Nat.zero_lt_one⟩)

/- Constant observation. -/

def obs (n : ℕ) : ∀ q : Unit, (fun _ : Unit => Fin n) q → (fun _ : Unit => Unit) q :=
  fun _ _ => ()

theorem frame_eq {n : ℕ} (f : (sig n).Op ()) (a : ∀ _, Fin n) (j : Fin ((sig n).arity f)) :
    frame (sig n) f a j = step := by
  funext x
  have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
    apply Fin.ext
    have := j.isLt
    change j.val < 1 at this
    show j.val = 0
    omega
  subst hj
  cases x with
  | none => rfl
  | some b =>
    show succ? (replaceArg a ⟨0, Nat.zero_lt_one⟩ b ⟨0, Nat.zero_lt_one⟩) = succ? b
    rw [replaceArg_same]

theorem iter_none {n : ℕ} (m : ℕ) : (step (n := n))^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_isSome {n : ℕ} (m : ℕ) (i : Fin n) :
    ((step (n := n))^[m] (some i)).isSome ↔ i.val + m < n := by
  induction m generalizing i with
  | zero => simp [i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : i.val + 1 < n
    · have hs : step (some i) = some ⟨i.val + 1, h⟩ := by simp [step, succ?, h]
      rw [hs, ih]
      simp only
      omega
    · have hs : step (some i) = none := by simp [step, succ?, h]
      rw [hs, iter_none]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega

/- All contexts of depth m are s^m. -/

theorem context_eq_iter {n : ℕ} {q r : Unit} {D : Option (Fin n) → Option (Fin n)} {m : ℕ}
    (h : IsContextN (sig n) q r D m) : D = (step (n := n))^[m] := by
  induction h with
  | ident q => rfl
  | cons f a j D m hD ih =>
    rw [ih, frame_eq, ← Function.iterate_succ]

theorem iter_isContextN {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsContextN (sig n) () () ((step (n := n))^[m]) m := by
  induction m with
  | zero => exact .ident ()
  | succ m ih =>
    have h := IsContextN.cons (S := sig n) () (fun _ => ⟨0, hn⟩) ⟨0, Nat.zero_lt_one⟩
      ((step (n := n))^[m]) m ih
    rw [frame_eq, ← Function.iterate_succ] at h
    exact h

theorem map_obs_iff {n : ℕ} (x y : Option (Fin n)) :
    x.map (obs n ()) = y.map (obs n ()) ↔ x.isSome = y.isSome := by
  cases x <;> cases y <;> simp [obs]

theorem totalCard_eq (n : ℕ) : totalCard (C := fun _ : Unit => Fin n) = n := by
  simp [totalCard]

theorem totalObs_eq {n : ℕ} (hn : 0 < n) : totalObs (obs n) = 1 := by
  simp only [totalObs, Finset.univ_unique, Finset.sum_singleton]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨(), ⟨⟨0, hn⟩, rfl⟩⟩⟩⟩

/- For n ≥ 2 the bound n − n₀ = n − 1 is attained. -/

/- Paper: Theorem 145 "Stabilization and exact bound on depth" (Section 2.7). -/
theorem depth_bound_attained (n : ℕ) (hn : 2 ≤ n) :
    totalCard (C := fun _ : Unit => Fin n) = n ∧ totalObs (obs n) = 1 ∧
    Graded (sig n) (obs n) (n - 2) () (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) ∧
    ¬ Graded (sig n) (obs n) (n - 1) () (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) ∧
    ∀ x y : Option (Fin n),
      ContextEquiv (sig n) (obs n) () x y ↔ Graded (sig n) (obs n) (n - 1) () x y := by
  refine ⟨totalCard_eq n, totalObs_eq (by omega), ?_, ?_, ?_⟩
  · intro r D m hm hD
    rw [context_eq_iter hD, map_obs_iff]
    have h0 := iter_isSome (n := n) m ⟨0, by omega⟩
    have h1 := iter_isSome (n := n) m ⟨1, by omega⟩
    simp only at h0 h1
    rw [Bool.eq_iff_iff, h0, h1]
    omega
  · intro h
    have h' := h () _ (n - 1) le_rfl (iter_isContextN (by omega) (n - 1))
    rw [map_obs_iff, Bool.eq_iff_iff, iter_isSome, iter_isSome] at h'
    simp only at h'
    omega
  · intro x y
    have hb := contextEquiv_iff_graded_bound (sig n) (obs n) (q := ()) x y
    rw [totalCard_eq, totalObs_eq (by omega)] at hb
    exact hb

end DepthExample

end

end LTIntRelease.LTInt.P01R

