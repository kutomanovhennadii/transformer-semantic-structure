/- Semantic invariants and carriers.
In the paper: Section 7.5.
Related paper statements: Theorem 727. -/
import LTIntRelease.Chapter07.Core.DuplicateWitness

import LTIntRelease.Chapter06.Core.LegacyCausalSlots

namespace LTIntRelease.LTInt.P06

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads DenseDecoder

open LTIntRelease.LTInt.P05

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def signVec (z : J → Bool) : J → ℝ := fun j => signVal (z j)

def signHinge (v : J → Bool) : Scalar J :=
  reluMap (add (constant (1 - (Fintype.card J : ℝ)))
    (sum (fun j => scale (signVal (v j)) (coord j))))

theorem sign_dot_self (z : J → Bool) :
    (∑ j,signVal (z j) * signVal (z j)) = (Fintype.card J : ℝ) := by
  have h : ∀ j,signVal (z j)*signVal (z j) = 1 := by
    intro j
    cases z j <;> norm_num [signVal]
  simp [h]

theorem sign_dot_other (v z : J → Bool) (h : v ≠ z) :
    (∑ j,signVal (v j) * signVal (z j)) ≤ (Fintype.card J : ℝ) - 2 := by
  classical
  have he : ∃ c,v c ≠ z c := by
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  obtain ⟨c,hc⟩ := he
  have hle : ∀ j,signVal (v j)*signVal (z j) ≤ 1 := by
    intro j
    cases v j <;> cases z j <;> norm_num [signVal]
  have hneg : signVal (v c)*signVal (z c) = -1 := by
    cases hv : v c <;> cases hz : z c <;> simp_all [signVal]
  have hsum : (∑ j ∈ (Finset.univ : Finset J).erase c,
      signVal (v j)*signVal (z j)) ≤
      (((Finset.univ : Finset J).erase c).card : ℝ) := by
    calc
      _ ≤ ∑ j ∈ (Finset.univ : Finset J).erase c,(1:ℝ) :=
        Finset.sum_le_sum fun j _ => hle j
      _ = _ := by simp
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset J)
    (fun j => signVal (v j)*signVal (z j)) (Finset.mem_univ c)
  have hp : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨c⟩
  have hc' : (((Finset.univ : Finset J).erase c).card : ℝ) =
      (Fintype.card J : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c),Finset.card_univ,
      Nat.cast_sub (by omega)]
    norm_num
  rw [hc'] at hsum
  dsimp at hsplit
  rw [hneg] at hsplit
  linarith

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem sign_hinge_eval (v z : J → Bool) :
    (signHinge v).eval (signVec z) = if v=z then 1 else 0 := by
  classical
  change max 0 (1-(Fintype.card J:ℝ)+∑ j,signVal (v j)*signVal (z j)) = _
  by_cases h : v=z
  · subst v
    rw [sign_dot_self,if_pos rfl]
    have he : 1-(Fintype.card J:ℝ)+(Fintype.card J:ℝ)=1 := by ring
    rw [he]
    norm_num
  · rw [if_neg h,max_eq_left]
    linarith [sign_dot_other v z h]

-- Exact affine-ReLU-affine update. Width is the cardinality of all
-- sign vertices; its finite sum is an actual LocalMaps.sum.

def signedFF (c : J) (F : (J → Bool) → ℝ) : LocalMap J J :=
  fun j => if j=c then
    sum (fun v : J → Bool => scale (F v - signVal (v c)) (signHinge v))
    else constant 0

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem signed_ff_eval (c : J) (F : (J → Bool) → ℝ)
    (z : J → Bool) :
    evalMap (signedFF c F) (signVec z) c = F z - signVal (z c) := by
  classical
  simp only [evalMap,signedFF,if_pos rfl]
  change (∑ v : J → Bool,(F v-signVal (v c))*(signHinge v).eval (signVec z)) = _
  simp [sign_hinge_eval,mul_ite]

variable {m d : ℕ}

def portValue (e : Fin d ≃ Fin m × Bool) (j : Fin m) :
    V d →ₗ[ℝ] V 1 where
  toFun x _ := (m+1:ℕ) * x (e.symm (j,false))
  map_add' := by intros; funext i; simp [mul_add]
  map_smul' := by intros; funext i; simp [mul_assoc,mul_comm,mul_left_comm]

def portOut (c : Fin d) : V 1 →ₗ[ℝ] V d where
  toFun x j := if j=c then x 0 else 0
  map_add' := by
    intros
    funext j
    by_cases h : j=c <;> simp [h]
  map_smul' := by
    intros
    funext j
    by_cases h : j=c <;> simp [h]

def duplicateHead (e : Fin d ≃ Fin m × Bool) (c : Fin d) : Head d :=
  semanticHead (q:=1) (by decide) (posIdentity 1) (posIdentity 1)
    (portValue e (e c).1) (portOut c)

def signTokens (t : Fin m → Bool) : ℕ → Option (Fin m × Bool) :=
  fun i => if h : i < m then some (⟨i,h⟩,t ⟨i,h⟩) else none

def signEmbedding (e : Fin d ≃ Fin m × Bool) :
    Option (Fin m × Bool) → V d
  | none => 0
  | some (j,b) => fun c => if c=e.symm (j,false) then signVal b else 0

def signInput (e : Fin d ≃ Fin m × Bool) (t : Fin m → Bool) : State d :=
  fun i => signEmbedding e (signTokens t i)

theorem sign_input_last (e : Fin d ≃ Fin m × Bool) (t : Fin m → Bool) :
    signInput e t m = 0 := by simp [signInput,signTokens,signEmbedding]

theorem port_value_single (e : Fin d ≃ Fin m × Bool)
    (t : Fin m → Bool) (j : Fin m) (i : ℕ) (hi : i ≤ m) (hne : i≠j.val) :
    portValue e j (signInput e t i) = 0 := by
  funext k
  by_cases h : i < m
  · have h' : (⟨i,h⟩ : Fin m) ≠ j := fun he => hne (congrArg Fin.val he)
    simp [portValue,signInput,signTokens,h,signEmbedding,h',Ne.symm h']
  · simp [portValue,signInput,signTokens,h,signEmbedding]

theorem port_value_at (e : Fin d ≃ Fin m × Bool)
    (t : Fin m → Bool) (j : Fin m) :
    portValue e j (signInput e t j.val) = fun _ => (m+1:ℕ)*signVal (t j) := by
  funext k
  simp [portValue,signInput,signTokens,j.isLt,signEmbedding]

theorem duplicate_raw_value (e : Fin d ≃ Fin m × Bool)
    (t : Fin m → Bool) (c : Fin d) :
    rawHead (duplicateHead e c) (signInput e t) m =
      fun _ => signVal (t (e c).1) := by
  unfold duplicateHead
  rw [semantic_raw_mean,
    semantic_single_mean m (e c).1.val (Nat.le_of_lt (e c).1.isLt)
      _ (fun i hi hn => port_value_single e t (e c).1 i hi hn),
    port_value_at]
  funext k
  change (1 / Hardy.N m) * ((m+1:ℕ)*signVal (t (e c).1)) = _
  have hn : (Hardy.N m : ℝ) = (m+1:ℕ) := by simp [Hardy.N]
  rw [hn]
  have hp : (0:ℝ) < (m+1:ℕ) := by positivity
  field_simp

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem duplicate_head_output (e : Fin d ≃ Fin m × Bool)
    (t : Fin m → Bool) (c k : Fin d) :
    headEval (duplicateHead e c) (signInput e t) m k =
      if k=c then signVal (t (e c).1) else 0 := by
  unfold headEval
  rw [duplicate_raw_value]
  simp [duplicateHead,semanticHead,physical_linear_local_eval,portOut]

-- Reindex the prescribed reader, not an arbitrary decoder probe.

def physicalReader (e : Fin d ≃ Fin m × Bool)
    (K : Set (Finset (Fin m))) (z : Fin d → Bool) : ℝ :=
  duplicateReader K (fun j => z (e.symm j))

def physicalBlock (e : Fin d ≃ Fin m × Bool) (c : Fin d)
    (K : Set (Finset (Fin m))) : Block d :=
  ⟨d,duplicateHead e,LocalMaps.identity,0,LocalMaps.identity,
    LocalMaps.identity,signedFF c (physicalReader e K),LocalMaps.identity⟩

-- Intervention replaces actual head outputs before their sum.

def mixedHeads (e : Fin d ≃ Fin m × Bool) (g : Finset (Fin d))
    (a v : Fin m → Bool) : V d :=
  fun k => ∑ c,
    if c∈g then headEval (duplicateHead e c) (signInput e a) m k
    else headEval (duplicateHead e c) (signInput e v) m k

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem mixed_heads_exact (e : Fin d ≃ Fin m × Bool)
    (g : Finset (Fin d)) (a v : Fin m → Bool) :
    mixedHeads e g a v = signVec
      (mix g (fun c => a (e c).1) (fun c => v (e c).1)) := by
  classical
  funext k
  unfold mixedHeads
  rw [Finset.sum_eq_single k]
  · by_cases hk : k∈g <;> simp [duplicate_head_output,signVec,mix,hk]
  · intro c _ hc
    by_cases h : c∈g <;> simp [h,duplicate_head_output,hc.symm]
  · simp

theorem physical_post_exact (e : Fin d ≃ Fin m × Bool) (c : Fin d)
    (K : Set (Finset (Fin m))) (z : Fin d → Bool) :
    evalMap (postMap (physicalBlock e c K)) (signVec z) c =
      physicalReader e K z := by
  change signVec z c + evalMap (signedFF c (physicalReader e K)) (signVec z) c = _
  rw [signed_ff_eval]
  unfold signVec
  ring

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem physical_mixed_reader_exact (e : Fin d ≃ Fin m × Bool) (c : Fin d)
    (K : Set (Finset (Fin m))) (g : Finset (Fin d)) (a v : Fin m → Bool) :
    evalMap (postMap (physicalBlock e c K))
      (signInput e v m + mixedHeads e g a v) c =
    physicalReader e K (mix g (fun j => a (e j).1) (fun j => v (e j).1)) := by
  rw [sign_input_last,zero_add,mixed_heads_exact,physical_post_exact]

def physicalModel (e : Fin d ≃ Fin m × Bool) (c : Fin d)
    (K : Set (Finset (Fin m))) :
    Model (Option (Fin m × Bool)) Bool d :=
  ⟨1,fun _=>physicalBlock e c K,signEmbedding e,fun _=>0,0,le_rfl,
    (fun _ j=>by simp),fun b=>if b then coord c else constant 0⟩

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem physical_natural_block (e : Fin d ≃ Fin m × Bool) (c : Fin d)
    (K : Set (Finset (Fin m))) (t : Fin m → Bool) :
    blockEval (physicalBlock e c K) (signInput e t) m c =
      physicalReader e K (fun j => t (e j).1) := by
  have hsum : headSum (physicalBlock e c K) (signInput e t) m =
      mixedHeads e Finset.univ t t := by
    funext k
    have hn : normalized (physicalBlock e c K) (signInput e t) = signInput e t := by
      funext i j
      rfl
    unfold headSum
    rw [hn]
    simp [physicalBlock,mixedHeads]
  have hres : attResidual (physicalBlock e c K) (signInput e t) m =
      signInput e t m + mixedHeads e Finset.univ t t := by
    funext k
    change signInput e t m k + headSum (physicalBlock e c K) (signInput e t) m k + 0 =
      signInput e t m k + mixedHeads e Finset.univ t t k
    rw [hsum,add_zero]
  change evalMap (postMap (physicalBlock e c K))
    (attResidual (physicalBlock e c K) (signInput e t) m) c = _
  rw [hres,physical_mixed_reader_exact,mix_univ]

/- Paper: Theorem 727 "Realization of prescribed compatibilities by a causal block" (Section 7.5). -/
theorem physical_natural_logits (e : Fin d ≃ Fin m × Bool) (c : Fin d)
    (K : Set (Finset (Fin m))) (h0 : ∅ ∈ K) (t : Fin m → Bool) :
    logits (physicalModel e c K) (signTokens t) m true = signProduct t ∧
    logits (physicalModel e c K) (signTokens t) m false = 0 := by
  have hin : input (physicalModel e c K) (signTokens t) = signInput e t := by
    funext i j
    simp [input,physicalModel,signInput]
  have hs : states (physicalModel e c K) (signTokens t) 1 =
      blockEval (physicalBlock e c K) (signInput e t) := by
    change blockEval (physicalBlock e c K) (input (physicalModel e c K) (signTokens t)) = _
    rw [hin]
  change evalMap (physicalModel e c K).readout
      (states (physicalModel e c K) (signTokens t) 1 m) true = _ ∧ _
  rw [hs]
  constructor
  · change blockEval (physicalBlock e c K) (signInput e t) m c = _
    rw [physical_natural_block]
    have he : (fun j : Fin m × Bool => t (e (e.symm j)).1) = duplicate t := by
      funext j
      simp [duplicate]
    unfold physicalReader
    rw [he,duplicate_natural K h0]
  · simp [logits,physicalModel,evalMap,constant]

end

end LTIntRelease.LTInt.P06

