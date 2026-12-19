/- Formation and reuse of semantic structures.
Related numbered paper statements: 490. -/
import LTIntRelease.Chapter06.Core.LegacyAddressInformation

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Pair

variable {Ω A R : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

variable (mu : Ω → ℝ) (hmu : ∀ w, 0 ≤ mu w) (h1 : ∑ w, mu w = 1)

-- The same actual current response is forced at each of the two
-- addresses if their operational class is equal.

include hmu h1 in
/- Paper statement 490 (partial). -/
theorem actual_F5_pair (J : ℕ)
    (B : ℕ → Ω → Bool) (current : Ω → Fin 2 → A)
    (cap0 : ℕ) (hc0pos : 0 < cap0) (code0 : Ω → Fin cap0)
    (hcode0 : ∀ w v, code0 w = code0 v → current w 0 = current v 0)
    (c0 : ℝ) (hc0 : Real.log (cap0:ℝ) ≤ c0 * Real.log 2)
    (S : ℕ → Ω → Fin 2 → R) (Q : ℕ → Type*)
    (q : ∀ l, Fin 2 → A → (Fin l → Fin 2 → R) → Q l)
    (read : ∀ l, Ω → Q l → R)
    (hS : (∀ w, current w 0 = current w 1) → ∀ l < J, ∀ w x,
      S l w x = read l w (q l x (current w 0) (pre S l w)))
    (cap : ℕ → ℕ) (hcpos : ∀ l < J, 0 < cap l)
    (code : ∀ l, (A × (Fin l → Fin 2 → R)) → Fin 2 → Ω → Fin (cap l))
    (hcode : (∀ w, current w 0 = current w 1) → ∀ l < J, ∀ t x w v,
      current w 0 = t.1 → pre S l w = t.2 →
      current v 0 = t.1 → pre S l v = t.2 →
      code l t x w = code l t x v →
      read l w (q l x t.1 t.2) = read l v (q l x t.1 t.2))
    (c : ℕ → ℝ) (hc : ∀ l < J, Real.log (cap l:ℝ) ≤ c l * Real.log 2)
    (guess : ℕ → (A × (Fin J → Fin 2 → R)) → Bool)
    (hstrict :
      (c0 + (2:ℝ) * (∑ l ∈ range J, c l)) * Real.log 2 +
        ∑ i ∈ range 2, binaryEntropyNats (prb mu
          (fun w => decide (B i w ≠ guess i (current w 0, pre S J w))) true)
        < ent mu (pre B 2)) :
    ∃ w, current w 0 ≠ current w 1 := by
  classical
  by_contra hn
  push_neg at hn
  have hcommon : ∀ w x, current w x = current w 0 := by
    intro w x
    fin_cases x
    · rfl
    · exact (hn w).symm
  have h := actual_F3 mu hmu h1 2 J B current (fun w => current w 0)
    hcommon cap0 hc0pos code0 hcode0 c0 hc0 S Q q read (hS hn)
    cap hcpos code (hcode hn) c hc guess
  norm_num only [Nat.cast_ofNat] at h
  exact (not_lt_of_ge h) hstrict

end Pair

end

end LTIntRelease.LTInt.P05

