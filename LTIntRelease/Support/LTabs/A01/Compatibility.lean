/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A01.Bounds
import LTIntRelease.Support.Literature.ModernDenseDecoder
import LTIntRelease.Support.Propagation
import LTIntRelease.Support.Literature.S7Structural

/- Compatibility with the existing finite-prefix semantics. -/
namespace LTIntRelease.LTabs.A01
open Set
noncomputable section

def extendStream {A : Type*} {n : ℕ} (x : Fin n → A) (fallback : A) : ℕ → A :=
  fun k => if h : k < n then x ⟨k,h⟩ else fallback

theorem extendStream_inside {A : Type*} {n : ℕ}
    (x : Fin n → A) (a : A) (i : Fin n) :
    extendStream x a i.val = x i := by
  simp [extendStream,i.isLt]

def finiteLogits {A O : Type*} {n : ℕ}
    (Z : LTIntRelease.Literature.ModernCausal.Logits A O) (fallback : A)
    (x : Fin n → A) (i : Fin n) : O → ℝ :=
  Z (extendStream x fallback) i.val

theorem finiteLogits_extend_independent {A O : Type*} {n : ℕ}
    (Z : LTIntRelease.Literature.ModernCausal.Logits A O)
    (hZ : LTIntRelease.Literature.ModernCausal.PrefixCausal Z)
    (x : Fin n → A) (a b : A) (i : Fin n) :
    finiteLogits Z a x i = finiteLogits Z b x i := by
  funext o
  apply hZ _ _ i.val _ o
  intro k hk
  have hkn : k < n := lt_of_le_of_lt hk i.isLt
  simp [extendStream,hkn]

theorem finiteLogits_causal {A O : Type*} {n : ℕ}
    (Z : LTIntRelease.Literature.ModernCausal.Logits A O)
    (hZ : LTIntRelease.Literature.ModernCausal.PrefixCausal Z) (a : A) :
    PrefixCausalOn (E := fun _ : Fin n => A) (F := fun _ => O → ℝ)
      (Θ := Unit) Set.univ (fun z => finiteLogits Z a z.1) := by
  intro x y hx hy hp i h
  funext o
  apply hZ _ _ i.val _ o
  intro k hk
  have hkn : k < n := lt_of_le_of_lt hk i.isLt
  simpa [extendStream,hkn] using h ⟨k,hkn⟩ hk

open LTIntRelease.Literature.ModernCausal.DenseDecoder in
theorem dense_finite_causal {A O : Type*} [Fintype A] [Fintype O]
    {d n : ℕ} (M : Model A O d) (a : A) :
    PrefixCausalOn (E := fun _ : Fin n => A) (F := fun _ => O → ℝ)
      (Θ := Unit) Set.univ (fun z => finiteLogits (logits M) a z.1) :=
  finiteLogits_causal (logits M) (model_prefix_causal M) a

theorem finiteLogits_consistent {A O : Type*}
    (Z : LTIntRelease.Literature.ModernCausal.Logits A O)
    (hZ : LTIntRelease.Literature.ModernCausal.PrefixCausal Z) (a : A) (cap : ℕ) :
    PrefixConsistentOn (E := fun _ => A) (F := fun _ => O → ℝ) (Θ := Unit)
      cap (fun _ => Set.univ) (fun n z => finiteLogits Z a z.1) := by
  intro m n hm h hn z hz
  refine ⟨Set.mem_univ _,?_⟩
  funext i o
  change Z (extendStream z.1 a) i.val o =
    Z (extendStream (restrictPrefix h z.1) a) i.val o
  apply hZ _ _ i.val _ o
  intro j hj
  have hjm : j < m := lt_of_le_of_lt hj i.isLt
  have hjn : j < n := hjm.trans_le h
  simp [extendStream,hjm,hjn,restrictPrefix]

open LTIntRelease.Literature.ModernCausal.DenseDecoder in
theorem dense_finite_consistent {A O : Type*} [Fintype A] [Fintype O]
    {d : ℕ} (M : Model A O d) (a : A) (cap : ℕ) :
    PrefixConsistentOn (E := fun _ => A) (F := fun _ => O → ℝ) (Θ := Unit)
      cap (fun _ => Set.univ) (fun n z => finiteLogits (logits M) a z.1) :=
  finiteLogits_consistent (logits M) (model_prefix_causal M) a cap

end
end LTIntRelease.LTabs.A01
