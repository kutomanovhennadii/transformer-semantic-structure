/- Helper lemmas of Theorems 538 and 539: the states and the responses of the causal transformer, natural and
after the removal, are smooth functions of all parameters. -/
import LTIntRelease.Chapter05.Section08.Lemmas.Continuation
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LTIntRelease.LTInt.Ch5
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

theorem rms_contDiff {D : ℕ} {ε : ℝ} (hε : 0 < ε) {g x : F → Fin D → ℝ} (hg : ContDiff ℝ n g)
    (hx : ContDiff ℝ n x) : ContDiff ℝ n fun y => rmsNorm ε (g y) 0 (x y) := by
  refine contDiff_pi.2 fun i => ?_
  have hxi := contDiff_pi.1 hx
  have hD : ∀ y, 0 < (∑ j, x y j ^ 2) / (D : ℝ) + ε := fun y => add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg _)) hε
  have h1 : ContDiff ℝ n fun y => (∑ j, x y j ^ 2) / (D : ℝ) + ε :=
    ((ContDiff.sum fun j _ => (hxi j).pow 2).div_const _).add contDiff_const
  have h2 : ContDiff ℝ n fun y => x y i / Real.sqrt ((∑ j, x y j ^ 2) / (D : ℝ) + ε) :=
    (hxi i).div (h1.sqrt fun y => (hD y).ne') fun y => (Real.sqrt_pos.2 (hD y)).ne'
  exact ((contDiff_pi.1 hg i).mul h2).add contDiff_const

section Block
variable {d w : ℕ} {p : F → BlockSlot d w → ℝ}

theorem attention_contDiff (hp : ∀ s, ContDiff ℝ n fun y => p y s) {h : F → Fin (d + 1) → ℝ}
    (hh : ContDiff ℝ n h) {m : ℕ} {M : F → Fin m → Fin (d + 1) → ℝ} (hM : ∀ j, ContDiff ℝ n fun y => M y j)
    (δ : Fin m → ℤ) :
    ContDiff ℝ n fun y => attentionMap (p y) (h y) ((univ : Finset (Fin m)).val.map fun j => (M y j, δ j)) := by
  have hhi := contDiff_pi.1 hh
  have hMi := fun j => contDiff_pi.1 (hM j)
  have hQ : ∀ a, ContDiff ℝ n fun y => attnQuery (p y) (h y) a := fun a => by
    show ContDiff ℝ n fun y => ∑ i, p y (.inr (.inl (false, a, i))) * h y i
    exact ContDiff.sum fun i _ => (hp _).mul (hhi i)
  have hKy : ∀ j a, ContDiff ℝ n fun y => attnKey (p y) (M y j) a := fun j a => by
    show ContDiff ℝ n fun y => ∑ i, p y (.inr (.inl (true, a, i))) * M y j i
    exact ContDiff.sum fun i _ => (hp _).mul (hMi j i)
  have hV : ∀ j c, ContDiff ℝ n fun y => attnValue (p y) (M y j) c := fun j c => by
    show ContDiff ℝ n fun y => ∑ i, p y (.inr (.inr (.inl (c, i)))) * M y j i
    exact ContDiff.sum fun i _ => (hp _).mul (hMi j i)
  have hw : ∀ j, ContDiff ℝ n fun y => attnWeight (p y) (h y) (M y j, δ j) := fun j => by
    have h1 := ((hQ 0).mul (hKy j 0)).add ((hQ 1).mul (hKy j 1))
    have h2 := ((hQ 1).mul (hKy j 0)).sub ((hQ 0).mul (hKy j 1))
    show ContDiff ℝ n fun y => Real.exp ((1 / Real.sqrt 2) *
      ((attnQuery (p y) (h y) 0 * attnKey (p y) (M y j) 0 + attnQuery (p y) (h y) 1 * attnKey (p y) (M y j) 1) *
          Real.cos (δ j : ℝ) +
        (attnQuery (p y) (h y) 1 * attnKey (p y) (M y j) 0 - attnQuery (p y) (h y) 0 * attnKey (p y) (M y j) 1) *
          Real.sin (δ j : ℝ)))
    exact ContDiff.exp (contDiff_const.mul ((h1.mul contDiff_const).add (h2.mul contDiff_const)))
  have he : (fun y => attentionMap (p y) (h y) ((univ : Finset (Fin m)).val.map fun j => (M y j, δ j))) =
      fun y i => ∑ c, p y (.inr (.inr (.inr (.inl (i, c))))) * ∑ j, attnWeight (p y) (h y) (M y j, δ j) /
        (∑ k, attnWeight (p y) (h y) (M y k, δ k)) * attnValue (p y) (M y j) c := by
    funext y i
    unfold attentionMap attnAggregate
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    rfl
  rw [he]
  refine contDiff_pi.2 fun i => ContDiff.sum fun c _ => (hp _).mul (ContDiff.sum fun j _ => ?_)
  refine ((hw j).div (ContDiff.sum fun k _ => hw k) fun y => ?_).mul (hV j c)
  exact (Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j, Finset.mem_univ _⟩).ne'

theorem swiglu_contDiff (hp : ∀ s, ContDiff ℝ n fun y => p y s) {x : F → Fin (d + 1) → ℝ}
    (hx : ContDiff ℝ n x) : ContDiff ℝ n fun y => swigluMap (p y) (x y) := by
  have hxi := contDiff_pi.1 hx
  have hs : ∀ t : F → ℝ, ContDiff ℝ n t → ContDiff ℝ n fun y => siluFun (t y) := fun t ht =>
    ht.div (contDiff_const.add ht.neg.exp) fun y => (add_pos one_pos (Real.exp_pos _)).ne'
  have hg : ∀ b a, ContDiff ℝ n fun y => ∑ j, gateUp (p y) b a j * x y j := fun b a => by
    show ContDiff ℝ n fun y => ∑ j, p y (.inr (.inr (.inr (.inr (.inl (b, a, j)))))) * x y j
    exact ContDiff.sum fun i _ => (hp _).mul (hxi i)
  refine contDiff_pi.2 fun c => ?_
  show ContDiff ℝ n fun y => ∑ a : Fin w, p y (.inr (.inr (.inr (.inr (.inr (c, a)))))) *
    (siluFun (∑ j, gateUp (p y) false a j * x y j) * ∑ j, gateUp (p y) true a j * x y j)
  exact ContDiff.sum fun a _ => (hp _).mul ((hs _ (hg false a)).mul (hg true a))

end Block

theorem removeChi_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : F → Bool × Bool → V}
    (hf : ∀ s, ContDiff ℝ n fun y => f y s) (s : Bool × Bool) :
    ContDiff ℝ n fun y => removeChi (f y) s :=
  (hf s).sub (((ContDiff.sum fun s' _ => (hf s').const_smul (chi s')).const_smul (1 / 4 : ℝ)).const_smul (chi s))

section Transformer
variable {A O : Type} {d L : ℕ} {w : Fin L → ℕ} {ε : ℝ} {θ : F → Theta A O d L w}

theorem message_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (k : ℕ)
    {x : F → Fin (d + 1) → ℝ} (hx : ContDiff ℝ n x) :
    ContDiff ℝ n fun y => ((transformer ε (θ y)).layer k).message (x y) := by
  by_cases hk : k < L
  · have e : ∀ y, (transformer ε (θ y)).layer k = blockLayer ε (layerWeights (θ y) ⟨k, hk⟩) := fun y => dif_pos hk
    simp only [e]
    exact rms_contDiff hε (contDiff_pi.2 fun j => hθ (.inr (.inr (.inr ⟨⟨k, hk⟩, .inl (false, j)⟩)))) hx
  · have e : ∀ y, (transformer ε (θ y)).layer k = ⟨fun x => x, fun x _ _ => x⟩ := fun y => dif_neg hk
    simp only [e]
    exact hx

theorem step_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (k m : ℕ)
    {x : F → Fin (d + 1) → ℝ} (hx : ContDiff ℝ n x) {M : F → Fin m → Fin (d + 1) → ℝ}
    (hM : ∀ j, ContDiff ℝ n fun y => M y j) :
    ContDiff ℝ n fun y => ((transformer ε (θ y)).layer k).step (x y) m (M y) := by
  by_cases hk : k < L
  · have e : ∀ y, (transformer ε (θ y)).layer k = blockLayer ε (layerWeights (θ y) ⟨k, hk⟩) := fun y => dif_pos hk
    simp only [e]
    have hp : ∀ s, ContDiff ℝ n fun y => layerWeights (θ y) ⟨k, hk⟩ s := fun s => hθ _
    have hg : ∀ b, ContDiff ℝ n fun y => normGain (layerWeights (θ y) ⟨k, hk⟩) b := fun b =>
      contDiff_pi.2 fun j => hp (.inl (b, j))
    have hz := hx.add (attention_contDiff hp (rms_contDiff hε (hg false) hx) hM
      fun j => ((j : ℕ) : ℤ) - ((m : ℤ) - 1))
    exact hz.add (swiglu_contDiff hp (rms_contDiff hε (hg true) hz))
  · have e : ∀ y, (transformer ε (θ y)).layer k = ⟨fun x => x, fun x _ _ => x⟩ := fun y => dif_neg hk
    simp only [e]
    exact hx

theorem state_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) :
    ∀ k p, ContDiff ℝ n fun y => (transformer ε (θ y)).state k p := by
  intro k
  induction k with
  | zero =>
    intro p
    show ContDiff ℝ n fun y => (p.getLast?).elim 0 (transformer ε (θ y)).embed
    cases p.getLast? with
    | none => exact contDiff_const
    | some a => exact contDiff_pi.2 fun j => hθ (.inl (a, j))
  | succ k ih =>
    intro p
    exact step_contDiff hε hθ k p.length (ih p) fun j => message_contDiff hε hθ k (ih _)

theorem cont_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (m : ℕ)
    {C : F → ℕ → ℕ → Fin (d + 1) → ℝ} (hC : ∀ k j, ContDiff ℝ n fun y => C y k j) :
    ∀ k q, ContDiff ℝ n fun y => (transformer ε (θ y)).cont m (C y) k q := by
  intro k
  induction k with
  | zero => exact fun q => state_contDiff hε hθ 0 q
  | succ k ih =>
    intro q
    refine step_contDiff hε hθ k (m + q.length) (ih q) fun j => ?_
    by_cases hj : (j : ℕ) < m
    · simp only [if_pos hj]
      exact hC k j
    · simp only [if_neg hj]
      exact message_contDiff hε hθ k (ih _)

theorem mixCache_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (ℒ : TwoPrefixes A)
    (s : Bool × Bool) (c : ℝ) (k j : ℕ) : ContDiff ℝ n fun y => (transformer ε (θ y)).mixCache ℒ s c k j := by
  have h : ∀ s', ContDiff ℝ n fun y => (transformer ε (θ y)).cacheOf ℒ s' k j := fun s' =>
    message_contDiff hε hθ k (state_contDiff hε hθ k _)
  exact (removeChi_contDiff h s).add
    (((ContDiff.sum fun s' _ => (h s').const_smul (chi s')).const_smul (1 / 4 : ℝ)).const_smul c)

theorem readout_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) {x : F → Fin (d + 1) → ℝ}
    (hx : ContDiff ℝ n x) (o : O) : ContDiff ℝ n fun y => (transformer ε (θ y)).readout (x y) o := by
  have h1 := contDiff_pi.1 (rms_contDiff hε (contDiff_pi.2 fun j => hθ (.inr (.inr (.inl j)))) hx)
  show ContDiff ℝ n fun y => ∑ j, θ y (.inr (.inl (o, j))) * rmsNorm ε (finalGain (θ y)) 0 (x y) j
  exact ContDiff.sum fun j _ => (hθ _).mul (h1 j)

theorem response_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (p : List A) (o : O) :
    ContDiff ℝ n fun y => (transformer ε (θ y)).response p o :=
  readout_contDiff hε hθ (state_contDiff hε hθ L p) o

theorem readMix_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (ℒ : TwoPrefixes A)
    (s : Bool × Bool) (c : ℝ) (q : List A) (o : O) :
    ContDiff ℝ n fun y => (transformer ε (θ y)).readMix ℒ s c q o :=
  readout_contDiff hε hθ (cont_contDiff hε hθ ℒ.m (mixCache_contDiff hε hθ ℒ s c) L q) o

theorem responseRem_contDiff (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (ℒ : TwoPrefixes A)
    (s : (Bool × Bool) × Bool) (o : O) :
    ContDiff ℝ n fun y => (transformer ε (θ y)).responseRem ℒ s o := by
  simp only [CausalNet.responseRem_eq]
  exact readMix_contDiff hε hθ ℒ s.1 0 (ℒ.t s.2) o

end Transformer

end
end LTIntRelease.LTInt.Ch5
