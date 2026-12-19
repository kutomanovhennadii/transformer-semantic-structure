/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernHardy

namespace LTIntRelease.Literature.ModernCausal
open scoped BigOperators
open Classical Hardy
noncomputable section

-- The following is a certificate interface, NOT a transformer definition.
-- Its fields must be proved for the actual architecture by the shared S5-R bridge.
abbrev Logits (A B : Type*) := (ℕ→A)→ℕ→B→ℝ
def Edit {A : Type*} (s t : ℕ→A) (j : ℕ) : Prop :=
  ∀ k,k ≠ j→s k=t k
def PrefixCausal {A B : Type*} (Z : Logits A B) : Prop :=
  ∀ s t i,(∀ j ≤ i,s j=t j)→∀ a,Z s i a=Z t i a

structure RecurrenceCertificate {A B : Type*} (Z : Logits A B) where
  depth : ℕ
  D : ℝ
  headLip : ℝ
  a : ℕ→ℝ
  b : ℕ→ℝ
  distance : ℕ→(ℕ→A)→(ℕ→A)→ℕ→ℝ
  D_nonneg : 0 ≤ D
  headLip_nonneg : 0 ≤ headLip
  a_nonneg : ∀ l,0 ≤ a l
  b_nonneg : ∀ l,0 ≤ b l
  distance_nonneg : ∀ l s t i,0 ≤ distance l s t i
  initial : ∀ s t j,Edit s t j→∀ i,distance 0 s t i ≤ D*spike j i
  step : ∀ s t l,l < depth→∀ i,
    distance (l+1) s t i ≤ a l*distance l s t i+b l*mean i (distance l s t)
  readout : ∀ s t i c,|Z s i c-Z t i c| ≤ headLip*distance depth s t i

def sensitivityBudget {A B : Type*} {Z : Logits A B}
    (C : RecurrenceCertificate Z) : ℝ :=
  C.headLip*coeffBudget C.depth C.a C.b C.D

theorem sensitivityBudget_nonneg {A B : Type*} {Z : Logits A B}
    (C : RecurrenceCertificate Z) : 0 ≤ sensitivityBudget C :=
  mul_nonneg C.headLip_nonneg
    (coeffBudget_nonneg _ _ _ _ C.a_nonneg C.b_nonneg C.D_nonneg)

theorem zero_depth_influence {A B : Type*} {Z : Logits A B}
    (C : RecurrenceCertificate Z) (hL:C.depth=0)
    (s t : ℕ→A) (j i : ℕ) (h:Edit s t j) (hi:j < i) (a : B) :
    Z s i a=Z t i a := by
  have h0 := C.initial s t j h i
  simp [spike,show i ≠ j by omega] at h0
  have h1 := C.readout s t i a
  rw [hL] at h1
  have h2 := mul_le_mul_of_nonneg_left h0 C.headLip_nonneg
  have he : |Z s i a-Z t i a| ≤ 0 := h1.trans (by simpa using h2)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

theorem certificate_sharp {A B : Type*} {Z : Logits A B}
    (C : RecurrenceCertificate Z) (s t : ℕ→A) (j i : ℕ)
    (h:Edit s t j) (hi:j < i) (a : B) :
    |Z s i a-Z t i a| ≤ sensitivityBudget C*envelope (C.depth-1) i := by
  cases hL : C.depth with
  | zero =>
    rw [zero_depth_influence C hL s t j i h hi a,sub_self,abs_zero]
    exact mul_nonneg (sensitivityBudget_nonneg C) (envelope_nonneg _ _)
  | succ k =>
    have h0 := C.initial s t j h
    have hs : ∀ l < k+1,∀ i,C.distance (l+1) s t i ≤ 
        C.a l*C.distance l s t i+C.b l*mean i (C.distance l s t) := by
      intro l hl i
      exact C.step s t l (by rw [hL]; exact hl) i
    have hd := recurrence_uniform (fun l=>C.distance l s t) j k C.a C.b C.D
      C.a_nonneg C.b_nonneg C.D_nonneg h0 hs i hi
    apply (C.readout s t i a).trans
    rw [hL,sensitivityBudget,hL,Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left hd C.headLip_nonneg).trans (le_of_eq (by ring))

theorem certificate_positional {A B : Type*} {Z : Logits A B}
    (C : RecurrenceCertificate Z) (s t : ℕ→A) (j i : ℕ)
    (h:Edit s t j) (hi:j < i) (a : B) :
    |Z s i a-Z t i a| ≤ 
      sensitivityBudget C*((1+Real.log (N i/N j))^(C.depth-1)/N i) := by
  have hlog : 0 ≤ Real.log (N i/N j) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (N_pos j)).2
    rw [one_mul]
    unfold N
    exact add_le_add_right (by exact_mod_cast hi.le) 1
  cases hL:C.depth with
  | zero =>
    rw [zero_depth_influence C hL s t j i h hi a,sub_self,abs_zero]
    exact mul_nonneg (sensitivityBudget_nonneg C)
      (div_nonneg (pow_nonneg (by linarith : 0 ≤ 1+Real.log (N i/N j)) _) (N_pos i).le)
  | succ k =>
    have hs : ∀ l < k+1,∀ i,C.distance (l+1) s t i ≤ 
        C.a l*C.distance l s t i+C.b l*mean i (C.distance l s t) := by
      intro l hl i
      exact C.step s t l (by rw [hL]; exact hl) i
    have hd := recurrence_sharp_tail (fun l=>C.distance l s t) j k C.a C.b C.D
      C.a_nonneg C.b_nonneg C.D_nonneg (C.initial s t j h) hs i hi
    have hpow : (max 1 (harmonicTail j i))^k ≤ (1+Real.log (N i/N j))^k :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
        (max_le (by linarith) (harmonicTail_log j i hi.le)) _
    have hC := coeffBudget_nonneg (k+1) C.a C.b C.D C.a_nonneg C.b_nonneg C.D_nonneg
    have hd' : C.distance (k+1) s t i ≤ 
        coeffBudget (k+1) C.a C.b C.D*((1+Real.log (N i/N j))^k/N i) := by
      rw [mul_div_assoc] at hd
      apply hd.trans
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpow (N_pos i).le) hC
    apply (C.readout s t i a).trans
    rw [hL,sensitivityBudget,hL,Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left hd' C.headLip_nonneg).trans (le_of_eq (by ring))

def UniformVanishing {A B : Type*} (Z : Logits A B) : Prop :=
  ∀ γ : ℝ,0 < γ→∃ k : ℕ,∀ i ≥ k,∀ j < i,∀ s t,Edit s t j→
    ∀ a,|Z s i a-Z t i a|<γ

theorem certificate_vanishing {A B : Type*} {Z : Logits A B}
    (C : RecurrenceCertificate Z) : UniformVanishing Z := by
  intro γ hγ
  obtain ⟨k,hk⟩ := vanish_scale (sensitivityBudget C) _
    (envelope_vanishes (C.depth-1)) γ hγ
  refine ⟨k,fun i hi j hj s t h a=>?_⟩
  exact (certificate_sharp C s t j i h hj a).trans_lt
    ((le_abs_self _).trans_lt (hk i hi))

def Margin {B : Type*} (z : B→ℝ) (a : B) (γ : ℝ) : Prop :=
  ∀ b,b ≠ a→γ ≤ z a-z b

theorem separated_labels {B : Type*} (z w : B→ℝ) (a b : B)
    (γ : ℝ) (hz:Margin z a γ) (hw:Margin w b γ)
    (hc:∀ c,|z c-w c|<γ) : a=b := by
  by_contra h
  have h1 := hz b (Ne.symm h)
  have h2 := hw a h
  have h3 := abs_lt.mp (hc a)
  have h4 := abs_lt.mp (hc b)
  linarith

def «prefix» {A : Type*} (s : ℕ→A) (i : ℕ) : List A :=
  List.ofFn (fun j : Fin (i+1)=>s j.val)
theorem prefix_length {A : Type*} (s : ℕ→A) (i : ℕ) :
    («prefix» s i).length=i+1 := by simp [«prefix»]
theorem prefix_ext {A : Type*} (s t : ℕ→A) (i : ℕ) (h:∀ j ≤ i,s j=t j) :
    «prefix» s i=«prefix» t i := by
  unfold «prefix»
  congr 1
  funext j
  exact h j.val (by have := j.isLt; omega)
def mix {A : Type*} (s t : ℕ→A) (k : ℕ) : ℕ→A :=
  fun j=>if j < k then t j else s j
theorem mix_edit {A : Type*} (s t : ℕ→A) (k : ℕ) :
    Edit (mix s t k) (mix s t (k+1)) k := by
  intro j h
  by_cases hj:j < k
  · simp [mix,hj,show j < k+1 by omega]
  · simp [mix,hj,show ¬j < k+1 by omega]

def RobustLaw {A B : Type*} (Z : Logits A B) (f : List A→B) (γ : ℝ) : Prop :=
  ∀ s i,Margin (Z s i) (f («prefix» s i)) γ

theorem eventual_last_at_length {A B : Type*} (Z : Logits A B)
    (hZ:UniformVanishing Z) (f : List A→B) (γ : ℝ) (hγ:0 < γ)
    (hf:RobustLaw Z f γ) :
    ∃ k : ℕ,∀ i ≥ k,∀ s t : ℕ→A,s i=t i→
      f («prefix» s i)=f («prefix» t i) := by
  obtain ⟨k,hk⟩ := hZ γ hγ
  refine ⟨k,?_⟩
  intro i hi s t hlast
  have hc : ∀ m ≤ i,f («prefix» (mix s t m) i)=f («prefix» s i) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have he := separated_labels _ _ _ _ γ
        (hf (mix s t m) i) (hf (mix s t (m+1)) i)
        (hk i hi m (by omega) _ _ (mix_edit s t m))
      exact he.symm.trans (ih (by omega))
  have he : «prefix» (mix s t i) i=«prefix» t i := by
    apply prefix_ext
    intro j hj
    by_cases h:j < i
    · simp [mix,h]
    · have hji:j=i := by omega
      subst j
      simp [mix,hlast]
  exact (hc i le_rfl).symm.trans (congrArg f he)

-- A property to be DERIVED from actual position-independent V/local maps.
def Homogeneous {A B : Type*} (Z : Logits A B) : Prop :=
  ∀ a i b,Z (fun _=>a) i b=Z (fun _=>a) 0 b

theorem homogeneous_necessary {A B : Type*} (Z : Logits A B)
    (hZ:UniformVanishing Z) (hh:Homogeneous Z)
    (f : List A→B) (γ : ℝ) (hγ:0 < γ) (hf:RobustLaw Z f γ) :
    ∃ k : ℕ,∃ g : A→B,∀ i ≥ k,∀ s : ℕ→A,f («prefix» s i)=g (s i) := by
  obtain ⟨k,hk⟩ := eventual_last_at_length Z hZ f γ hγ hf
  let g : A→B := fun a=>f («prefix» (fun _=>a) 0)
  refine ⟨k,g,?_⟩
  intro i hi s
  apply (hk i hi s (fun _=>s i) rfl).trans
  apply separated_labels _ _ _ _ γ (hf (fun _=>s i) i) (hf (fun _=>s i) 0)
  intro b
  rw [hh (s i) i b,sub_self,abs_zero]
  exact hγ

def bosStream {A : Type*} (s : ℕ→A) : ℕ→Option A
  | 0=>none
  | i+1=>some (s i)
def constStream {A : Type*} (a : A) : ℕ→Option A := fun _=>some a
theorem bos_edit {A : Type*} (s t : ℕ→A) (j : ℕ) (h:Edit s t j) :
    Edit (bosStream s) (bosStream t) (j+1) := by
  intro k hk
  cases k with
  | zero=>rfl
  | succ k=>
    simp only [bosStream,Option.some.injEq]
    exact h k (by omega)
theorem bos_const_edit {A : Type*} (a : A) :
    Edit (bosStream (fun _=>a)) (constStream a) 0 := by
  intro k hk
  cases k with
  | zero=>omega
  | succ k=>rfl
def bosLogits {A B : Type*} (Z : Logits (Option A) B) : Logits A B :=
  fun s i=>Z (bosStream s) (i+1)

theorem bos_vanishing {A B : Type*} (Z : Logits (Option A) B)
    (hZ:UniformVanishing Z) : UniformVanishing (bosLogits Z) := by
  intro γ hγ
  obtain ⟨k,hk⟩ := hZ γ hγ
  exact ⟨k,fun i hi j hj s t h a=>
    hk (i+1) (by omega) (j+1) (by omega) _ _ (bos_edit s t j h) a⟩

-- Crucial: no assumption that the all-a baseline belongs to the task domain
-- or has a correct target. Only the BOS-prefixed law is assumed robust.
theorem bos_homogeneous_necessary {A B : Type*} (Z : Logits (Option A) B)
    (hZ:UniformVanishing Z) (hh:Homogeneous Z)
    (f : List A→B) (γ : ℝ) (hγ:0 < γ) (hf:RobustLaw (bosLogits Z) f γ) :
    ∃ k : ℕ,∃ g : A→B,∀ i ≥ k,∀ s : ℕ→A,f («prefix» s i)=g (s i) := by
  obtain ⟨k,hk⟩ := eventual_last_at_length (bosLogits Z) (bos_vanishing Z hZ) f γ hγ hf
  obtain ⟨m,hm⟩ := hZ (γ/3) (by linarith)
  let K := max k m
  let g : A→B := fun a=>f («prefix» (fun _=>a) K)
  refine ⟨K,g,?_⟩
  intro i hi s
  apply (hk i ((le_max_left _ _).trans hi) s (fun _=>s i) rfl).trans
  apply separated_labels _ _ _ _ γ (hf (fun _=>s i) i) (hf (fun _=>s i) K)
  intro b
  have h1 := hm (i+1) (by dsimp [K] at hi; omega) 0 (by omega) _ _
    (bos_const_edit (s i)) b
  have h2 := hm (K+1) (by dsimp [K]; omega) 0 (by omega) _ _
    (bos_const_edit (s i)) b
  change |Z (bosStream (fun _=>s i)) (i+1) b-Z (constStream (s i)) (i+1) b|<γ/3 at h1
  change |Z (bosStream (fun _=>s i)) (K+1) b-Z (constStream (s i)) (K+1) b|<γ/3 at h2
  rw [show Z (constStream (s i)) (i+1) b=Z (constStream (s i)) 0 b from hh (some (s i)) _ _] at h1
  rw [show Z (constStream (s i)) (K+1) b=Z (constStream (s i)) 0 b from hh (some (s i)) _ _] at h2
  unfold bosLogits
  apply abs_lt.mpr
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  constructor <;> linarith

end
end LTIntRelease.Literature.ModernCausal
