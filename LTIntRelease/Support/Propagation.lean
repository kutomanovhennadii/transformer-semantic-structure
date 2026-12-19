/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Architecture

namespace LTIntRelease.Propagation
open scoped BigOperators Topology
open Filter Asymptotics

-- A.3: real parameter t measures displacement from the ideal model.
-- Finite sums, masks and the input token count are fixed during differentiation.
theorem sum_deriv {I : Type} (s : Finset I) (f : I → ℝ → ℝ)
    (df : I → ℝ) (x : ℝ)
    (h : ∀ j ∈ s, HasDerivAt (f j) (df j) x) :
    HasDerivAt (fun t => ∑ j ∈ s, f j t) (∑ j ∈ s, df j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const x (0 : ℝ))
  | @insert j s hj ih =>
    have h₁ := h j (Finset.mem_insert_self j s)
    have h₂ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert hj] using h₁.add h₂

-- This is the actual little-o remainder, not just a formal symbol δ.
theorem first_order_remainder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {df : E}
    (h : HasDerivAt f df 0) :
    (fun t : ℝ => f t - f 0 - t • df) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t) := by
  simpa only [sub_zero] using h.isLittleO

noncomputable def affineMat {d : Nat} (A dA : Mat d) (t : ℝ) : Mat d :=
  fun i j => A i j + t * dA i j

theorem matVec_affine {d : Nat} (A dA : Mat d) (v : Vec d) (t : ℝ) :
    matVec (affineMat A dA t) v =
      fun k => matVec A v k + t * matVec dA v k := by
  funext k
  unfold matVec affineMat
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

noncomputable def logitLinear {n d : Nat} (Q K dQ dK : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) : ℝ :=
  dot (matVec dQ (v i)) (matVec K (v j)) +
    dot (matVec Q (v i)) (matVec dK (v j))

noncomputable def logitMixed {n d : Nat} (dQ dK : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) : ℝ :=
  dot (matVec dQ (v i)) (matVec dK (v j))

-- (20), exact finite expansion of the exponent, including the mixed term.
theorem logit_exact {n d : Nat} (Q K dQ dK : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) (t : ℝ) :
    logit (affineMat Q dQ t) (affineMat K dK t) v i j =
      logit Q K v i j + t * logitLinear Q K dQ dK v i j +
        t^2 * logitMixed dQ dK v i j := by
  unfold logit logitLinear logitMixed
  rw [matVec_affine, matVec_affine]
  unfold dot
  calc
    _ = ∑ k : Fin d, (((matVec Q (v i) k * matVec K (v j) k +
        t * (matVec dQ (v i) k * matVec K (v j) k)) +
        t * (matVec Q (v i) k * matVec dK (v j) k)) +
        t^2 * (matVec dQ (v i) k * matVec dK (v j) k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

theorem quadratic_deriv_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a + t*b + t^2*c) b 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) a).add
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) b))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul (hasDerivAt_const (0 : ℝ) c))
  convert h using 1 <;> simp <;> ring

theorem logit_deriv {n d : Nat} (Q K dQ dK : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) :
    HasDerivAt (fun t => logit (affineMat Q dQ t) (affineMat K dK t) v i j)
      (logitLinear Q K dQ dK v i j) 0 := by
  simp_rw [logit_exact]
  exact quadratic_deriv_zero _ _ _

theorem exp_logit_deriv {n d : Nat} (Q K dQ dK : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) :
    HasDerivAt
      (fun t => Real.exp (logit (affineMat Q dQ t) (affineMat K dK t) v i j))
      (Real.exp (logit Q K v i j) * logitLinear Q K dQ dK v i j) 0 := by
  simpa [logit_exact] using (logit_deriv Q K dQ dK v i j).exp

-- The exact exponential remainder, not an identity claiming finite δ = differential.
theorem exp_quadratic_remainder (a b c t : ℝ) :
    Real.exp (a+t*b+t^2*c) - Real.exp a - t*(Real.exp a*b) =
      Real.exp a * (Real.exp (t*b+t^2*c) - 1 - t*b) := by
  rw [show a+t*b+t^2*c = a+(t*b+t^2*c) by ring, Real.exp_add]
  ring

theorem exp_quadratic_little_o (a b c : ℝ) :
    (fun t : ℝ => Real.exp (a+t*b+t^2*c) - Real.exp a -
      t*(Real.exp a*b)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t) := by
  have h := (quadratic_deriv_zero a b c).exp
  have h' : HasDerivAt (fun t : ℝ => Real.exp (a+t*b+t^2*c))
      (Real.exp a*b) 0 := by simpa using h
  simpa [smul_eq_mul] using first_order_remainder h'

-- (19), scalar coordinate of the vector-valued weighted mean.
noncomputable def mean {I : Type} (s : Finset I) (a x : I → ℝ) : ℝ :=
  (∑ j ∈ s, a j * x j) / (∑ j ∈ s, a j)

theorem centered_sum {I : Type} (s : Finset I) (da x : I → ℝ) (y : ℝ) :
    (∑ j ∈ s, da j * (x j-y)) =
      (∑ j ∈ s, da j*x j) - (∑ j ∈ s, da j)*y := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_mul]

theorem mean_exact_fixed {I : Type} (s : Finset I) (a b x : I → ℝ)
    (ha : (∑ j ∈ s, a j) ≠ 0) (hb : (∑ j ∈ s, b j) ≠ 0) :
    mean s b x - mean s a x =
      (∑ j ∈ s, (b j-a j)*(x j-mean s a x)) / (∑ j ∈ s, b j) := by
  rw [centered_sum]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  unfold mean
  field_simp [ha, hb] <;> ring

theorem mean_finite_remainder {I : Type} (s : Finset I) (a b x : I → ℝ)
    (ha : (∑ j ∈ s, a j) ≠ 0) (hb : (∑ j ∈ s, b j) ≠ 0) :
    let C := ∑ j ∈ s, (b j-a j)*(x j-mean s a x)
    mean s b x - mean s a x - C/(∑ j ∈ s, a j) =
      -((∑ j ∈ s, b j)-(∑ j ∈ s, a j))*C /
        ((∑ j ∈ s, a j)*(∑ j ∈ s, b j)) := by
  dsimp only
  rw [mean_exact_fixed s a b x ha hb]
  field_simp [ha, hb] <;> ring

-- Later layers: changed values x_j add an exact separate term.
theorem mean_exact_moving {I : Type} (s : Finset I) (a b x y : I → ℝ)
    (ha : (∑ j ∈ s, a j) ≠ 0) (hb : (∑ j ∈ s, b j) ≠ 0) :
    mean s b y - mean s a x =
      ((∑ j ∈ s, (b j-a j)*(x j-mean s a x)) +
        ∑ j ∈ s, b j*(y j-x j)) / (∑ j ∈ s, b j) := by
  have h := mean_exact_fixed s a b x ha hb
  have hv : mean s b y - mean s b x =
      (∑ j ∈ s, b j*(y j-x j)) / (∑ j ∈ s, b j) := by
    unfold mean
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, sub_div]
  rw [add_div, ← h, ← hv]
  ring

theorem mean_deriv_moving {I : Type} (s : Finset I)
    (a x : I → ℝ → ℝ) (da dx : I → ℝ)
    (ha : ∀ j ∈ s, HasDerivAt (a j) (da j) 0)
    (hx : ∀ j ∈ s, HasDerivAt (x j) (dx j) 0)
    (hn : (∑ j ∈ s, a j 0) ≠ 0) :
    HasDerivAt (fun t => mean s (fun j => a j t) (fun j => x j t))
      (((∑ j ∈ s, da j*(x j 0-mean s (fun k => a k 0) (fun k => x k 0))) +
        ∑ j ∈ s, a j 0*dx j) / (∑ j ∈ s, a j 0)) 0 := by
  have hN := sum_deriv s a da 0 ha
  have hU := sum_deriv s (fun j t => a j t*x j t)
    (fun j => da j*x j 0+a j 0*dx j) 0
    (fun j hj => (ha j hj).mul (hx j hj))
  have h := hU.div hN hn
  have hcoef :
      (((∑ j ∈ s, (da j*x j 0+a j 0*dx j))*(∑ j ∈ s, a j 0) -
        (∑ j ∈ s, a j 0*x j 0)*(∑ j ∈ s, da j)) /
        (∑ j ∈ s, a j 0)^2) =
      ((∑ j ∈ s, da j*(x j 0-mean s (fun k => a k 0) (fun k => x k 0))) +
        ∑ j ∈ s, a j 0*dx j) / (∑ j ∈ s, a j 0) := by
    rw [centered_sum, Finset.sum_add_distrib]
    unfold mean
    field_simp [hn] <;> ring
  rw [hcoef] at h
  exact h

theorem mean_deriv_fixed {I : Type} (s : Finset I)
    (a : I → ℝ → ℝ) (x da : I → ℝ)
    (ha : ∀ j ∈ s, HasDerivAt (a j) (da j) 0)
    (hn : (∑ j ∈ s, a j 0) ≠ 0) :
    HasDerivAt (fun t => mean s (fun j => a j t) x)
      ((∑ j ∈ s, da j*(x j-mean s (fun k => a k 0) x)) /
        (∑ j ∈ s, a j 0)) 0 := by
  simpa using mean_deriv_moving s a (fun j _ => x j) da (fun _ => 0)
    ha (fun j _ => hasDerivAt_const 0 (x j)) hn

theorem attention_mean {n d : Nat} (mode : MaskKind) (L : Layer d)
    (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) :
    attention mode L v i k =
      mean (keys mode i) (fun j => Real.exp (logit L.Q L.K v i j)) (fun j => v j k) := by
  unfold attention weight mean normalizer
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def perturbedLayer {d : Nat} (L : Layer d) (dQ dK : Mat d)
    (t : ℝ) : Layer d :=
  { Q := affineMat L.Q dQ t, K := affineMat L.K dK t, phi := L.phi }

-- (19)+(20) as one actual derivative of the S2 attention, coordinate k.
theorem attention_deriv_fixed {n d : Nat} (mode : MaskKind) (L : Layer d)
    (dQ dK : Mat d) (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) :
    HasDerivAt (fun t => attention mode (perturbedLayer L dQ dK t) v i k)
      (∑ j ∈ keys mode i, weight (keys mode i) (logit L.Q L.K v i) j *
        logitLinear L.Q L.K dQ dK v i j * (v j k-attention mode L v i k)) 0 := by
  let s := keys mode i
  let z := logit L.Q L.K v i
  let a : Fin n → ℝ → ℝ := fun j t =>
    Real.exp (logit (affineMat L.Q dQ t) (affineMat L.K dK t) v i j)
  let da : Fin n → ℝ := fun j => Real.exp (z j) * logitLinear L.Q L.K dQ dK v i j
  have ha : ∀ j ∈ s, HasDerivAt (a j) (da j) 0 := by
    intro j _
    exact exp_logit_deriv L.Q L.K dQ dK v i j
  have hz : (fun j => a j 0) = fun j => Real.exp (z j) := by
    funext j
    simp [a, z, logit_exact]
  have hn : (∑ j ∈ s, a j 0) ≠ 0 := by
    rw [hz]
    exact ne_of_gt (normalizer_pos s z (keys_nonempty mode i))
  have h := mean_deriv_fixed s a (fun j => v j k) da ha hn
  have hf : (fun t => attention mode (perturbedLayer L dQ dK t) v i k) =
      fun t => mean s (fun j => a j t) (fun j => v j k) := by
    funext t
    exact attention_mean mode (perturbedLayer L dQ dK t) v i k
  rw [hf, hz] at *
  have hcoef :
      (∑ j ∈ s, da j*(v j k-mean s (fun j => Real.exp (z j)) (fun j => v j k))) /
        (∑ j ∈ s, Real.exp (z j)) =
      ∑ j ∈ s, weight s z j * logitLinear L.Q L.K dQ dK v i j *
        (v j k-attention mode L v i k) := by
    rw [← attention_mean mode L v i k, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold da weight normalizer
    ring
  rw [hcoef] at h
  exact h

-- Full input variation: product rule applied to actual matrix-vector and dot operations.
theorem matVec_deriv_moving {d : Nat} (A : ℝ → Mat d) (v : ℝ → Vec d)
    (dA : Mat d) (dv : Vec d) (i : Fin d)
    (hA : ∀ j k, HasDerivAt (fun t => A t j k) (dA j k) 0)
    (hv : ∀ k, HasDerivAt (fun t => v t k) (dv k) 0) :
    HasDerivAt (fun t => matVec (A t) (v t) i)
      (matVec dA (v 0) i + matVec (A 0) dv i) 0 := by
  have h := sum_deriv Finset.univ (fun k t => A t i k*v t k)
    (fun k => dA i k*v 0 k+A 0 i k*dv k) 0
    (fun k _ => (hA i k).mul (hv k))
  simpa [matVec, Finset.sum_add_distrib] using h

theorem dot_deriv_moving {d : Nat} (u v : ℝ → Vec d) (du dv : Vec d)
    (hu : ∀ k, HasDerivAt (fun t => u t k) (du k) 0)
    (hv : ∀ k, HasDerivAt (fun t => v t k) (dv k) 0) :
    HasDerivAt (fun t => dot (u t) (v t))
      (dot du (v 0) + dot (u 0) dv) 0 := by
  have h := sum_deriv Finset.univ (fun k t => u t k*v t k)
    (fun k => du k*v 0 k+u 0 k*dv k) 0
    (fun k _ => (hu k).mul (hv k))
  simpa [dot, Finset.sum_add_distrib] using h

noncomputable def movingLogitRate {n d : Nat} (Q K dQ dK : Mat d)
    (v dv : Seq (Vec d) n) (i j : Fin n) : ℝ :=
  dot (matVec dQ (v i) + matVec Q (dv i)) (matVec K (v j)) +
    dot (matVec Q (v i)) (matVec dK (v j) + matVec K (dv j))

theorem logit_deriv_moving {n d : Nat} (Q K : ℝ → Mat d)
    (v : ℝ → Seq (Vec d) n) (dQ dK : Mat d) (dv : Seq (Vec d) n)
    (i j : Fin n)
    (hQ : ∀ a b, HasDerivAt (fun t => Q t a b) (dQ a b) 0)
    (hK : ∀ a b, HasDerivAt (fun t => K t a b) (dK a b) 0)
    (hv : ∀ a b, HasDerivAt (fun t => v t a b) (dv a b) 0) :
    HasDerivAt (fun t => logit (Q t) (K t) (v t) i j)
      (movingLogitRate (Q 0) (K 0) dQ dK (v 0) dv i j) 0 := by
  exact dot_deriv_moving
    (fun t => matVec (Q t) (v t i)) (fun t => matVec (K t) (v t j))
    (matVec dQ (v 0 i)+matVec (Q 0) (dv i))
    (matVec dK (v 0 j)+matVec (K 0) (dv j))
    (fun k => matVec_deriv_moving Q (fun t => v t i) dQ (dv i) k hQ (hv i))
    (fun k => matVec_deriv_moving K (fun t => v t j) dK (dv j) k hK (hv j))

-- A moving input has both a centered weight term and a value derivative.
theorem softmax_mean_deriv_moving {I : Type} (s : Finset I)
    (z x : I → ℝ → ℝ) (dz dx : I → ℝ) (hs : s.Nonempty)
    (hz : ∀ j ∈ s, HasDerivAt (z j) (dz j) 0)
    (hx : ∀ j ∈ s, HasDerivAt (x j) (dx j) 0) :
    HasDerivAt (fun t => mean s (fun j => Real.exp (z j t)) (fun j => x j t))
      (∑ j ∈ s, weight s (fun k => z k 0) j *
        (dz j*(x j 0-mean s (fun k => Real.exp (z k 0)) (fun k => x k 0)) + dx j)) 0 := by
  have hn := ne_of_gt (normalizer_pos s (fun j => z j 0) hs)
  have h := mean_deriv_moving s (fun j t => Real.exp (z j t)) x
    (fun j => Real.exp (z j 0)*dz j) dx
    (fun j hj => (hz j hj).exp) hx hn
  convert h using 1
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold weight normalizer
  ring

-- (22): joint Fréchet derivative; all directions evaluated at the same base point.
theorem joint_path_rule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ × E → F) (D : (ℝ × E) →L[ℝ] F)
    (V : ℝ → E) (dV : E)
    (hφ : HasFDerivAt φ D (0, V 0)) (hV : HasDerivAt V dV 0) :
    HasDerivAt (fun t => φ (t, V t)) (D (1,dV)) 0 := by
  have hp : HasDerivAt (fun t : ℝ => (t, V t)) (1,dV) 0 :=
    (hasDerivAt_id 0).prod hV
  exact hφ.comp_hasDerivAt 0 hp

theorem nonlinear_deriv_moving {d : Nat}
    (φ : ℝ × (Vec d × Vec d) → Vec d)
    (D : (ℝ × (Vec d × Vec d)) →L[ℝ] Vec d)
    (V W : ℝ → Vec d) (dV dW : Vec d)
    (hφ : HasFDerivAt φ D (0,(V 0,W 0)))
    (hV : HasDerivAt V dV 0) (hW : HasDerivAt W dW 0) :
    HasDerivAt (fun t => φ (t,(V t,W t)))
      (D (1,(0,0)) + D (0,(dV,0)) + D (0,(0,dW))) 0 := by
  have h := joint_path_rule φ D (fun t => (V t,W t)) (dV,dW) hφ (hV.prod hW)
  have he : ((1 : ℝ),(dV,dW)) =
      (1,(0,0)) + (0,(dV,0)) + (0,(0,dW)) := by simp
  rw [he, map_add, map_add] at h
  exact h

theorem nonlinear_deriv_fixed {d : Nat}
    (φ : ℝ × (Vec d × Vec d) → Vec d)
    (D : (ℝ × (Vec d × Vec d)) →L[ℝ] Vec d)
    (V : ℝ → Vec d) (w dV : Vec d)
    (hφ : HasFDerivAt φ D (0,(V 0,w))) (hV : HasDerivAt V dV 0) :
    HasDerivAt (fun t => φ (t,(V t,w))) (D (1,(0,0)) + D (0,(dV,0))) 0 := by
  simpa using nonlinear_deriv_moving φ D V (fun _ => w) dV 0
    hφ hV (hasDerivAt_const 0 w)

-- A finite stack of differentiable layer curves. Each local derivative is at
-- the actual base state, and includes both parameter and input directions.
def curveStack {E : Type*} (layers : List (ℝ × E → E))
    (V : ℝ → E) : ℝ → E :=
  match layers with
  | [] => V
  | L::ls => curveStack ls (fun t => L (t,V t))

inductive StackLinearization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (ℝ × E → E) → (ℝ → E) → E → E → Prop
  | nil (V : ℝ → E) (dV : E) : StackLinearization [] V dV dV
  | cons (L : ℝ × E → E) (ls : List (ℝ × E → E)) (V : ℝ → E) (dV out : E)
      (D : (ℝ × E) →L[ℝ] E)
      (hL : HasFDerivAt L D (0,V 0))
      (htail : StackLinearization ls (fun t => L (t,V t)) (D (1,dV)) out) :
      StackLinearization (L::ls) V dV out

theorem stack_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ls : List (ℝ × E → E)} {V : ℝ → E} {dV out : E}
    (h : StackLinearization ls V dV out) (hV : HasDerivAt V dV 0) :
    HasDerivAt (curveStack ls V) out 0 := by
  induction h with
  | nil V dV => exact hV
  | cons L ls V dV out D hL htail ih =>
    exact ih (joint_path_rule L D V dV hL hV)

-- P-017: even a differentiable layer can annihilate a nonzero input rate.
theorem constant_layer_erases (V : ℝ → ℝ) :
    HasDerivAt (fun t : ℝ => (fun _ : ℝ × ℝ => (0 : ℝ)) (t,V t)) 0 0 :=
  hasDerivAt_const 0 0

-- M-089 / P-019: normalize relative to a selected maximal logit.
noncomputable def relativeSum {I : Type} (s : Finset I) (z : I → ℝ)
    (m : I) (t : ℝ) : ℝ := ∑ j ∈ s, Real.exp (t*(z j-z m))

theorem relativeSum_pos {I : Type} (s : Finset I) (z : I → ℝ)
    (m : I) (t : ℝ) (hs : s.Nonempty) :
    0 < relativeSum s z m t := by
  unfold relativeSum
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) hs

theorem scaled_weight_relative {I : Type} (s : Finset I) (z : I → ℝ)
    (m j : I) (t : ℝ) (hs : s.Nonempty) :
    weight s (fun k => t*z k) j =
      Real.exp (t*(z j-z m)) / relativeSum s z m t := by
  have he (k : I) : Real.exp (t*z k) =
      Real.exp (t*z m)*Real.exp (t*(z k-z m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hN : normalizer s (fun k => t*z k) =
      Real.exp (t*z m)*relativeSum s z m t := by
    unfold normalizer relativeSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => he k)
  unfold weight
  rw [hN, he j]
  field_simp [ne_of_gt (Real.exp_pos (t*z m)),
    ne_of_gt (relativeSum_pos s z m t hs)]
  ring

noncomputable def maxIndicator {I : Type} (z : I → ℝ) (m j : I) : ℝ :=
  if z j = z m then 1 else 0

noncomputable def maxCount {I : Type} (s : Finset I) (z : I → ℝ) (m : I) : ℝ :=
  ∑ j ∈ s, maxIndicator z m j

theorem maxCount_pos {I : Type} (s : Finset I) (z : I → ℝ) (m : I)
    (hm : m ∈ s) : 0 < maxCount s z m := by
  have h : maxIndicator z m m ≤ maxCount s z m := by
    unfold maxCount
    exact Finset.single_le_sum (fun j _ => by unfold maxIndicator; split <;> norm_num) hm
  simp [maxIndicator] at h
  linarith

theorem exp_negative_scale_limit (a : ℝ) (ha : a < 0) :
    Tendsto (fun t : ℝ => Real.exp (t*a)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t*a) atTop atBot := by
    refine tendsto_atBot.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b/a)] with t ht
    calc
      t*a ≤ (b/a)*a := mul_le_mul_of_nonpos_right ht (le_of_lt ha)
      _ = b := div_mul_cancel₀ b (ne_of_lt ha)
  exact Real.tendsto_exp_atBot.comp h

theorem relative_term_limit {I : Type} (z : I → ℝ) (m j : I)
    (hj : z j ≤ z m) :
    Tendsto (fun t : ℝ => Real.exp (t*(z j-z m))) atTop (𝓝 (maxIndicator z m j)) := by
  by_cases he : z j = z m
  · simpa [he, maxIndicator] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  · have hn : z j-z m < 0 := sub_neg.mpr (lt_of_le_of_ne hj he)
    simpa [maxIndicator, he] using exp_negative_scale_limit (z j-z m) hn

theorem sum_limit {I : Type} (s : Finset I) (f : I → ℝ → ℝ) (a : I → ℝ)
    (h : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 (a j))) :
    Tendsto (fun t => ∑ j ∈ s, f j t) atTop (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  | @insert j s hj ih =>
    have h₁ := h j (Finset.mem_insert_self j s)
    have h₂ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert hj] using h₁.add h₂

-- Includes ties: every maximizing index receives reciprocal maxCount;
-- nonmaximizers receive zero. Membership j ∈ s is required (masked keys).
theorem softmax_maxima_limit {I : Type} (s : Finset I) (z : I → ℝ)
    (m j : I) (hm : m ∈ s) (hj : j ∈ s)
    (hmax : ∀ k ∈ s, z k ≤ z m) :
    Tendsto (fun t : ℝ => weight s (fun k => t*z k) j) atTop
      (𝓝 (maxIndicator z m j / maxCount s z m)) := by
  have hN : Tendsto (relativeSum s z m) atTop (𝓝 (maxCount s z m)) :=
    sum_limit s (fun k t => Real.exp (t*(z k-z m))) (maxIndicator z m)
      (fun k hk => relative_term_limit z m k (hmax k hk))
  have h := (relative_term_limit z m j (hmax j hj)).div hN
    (ne_of_gt (maxCount_pos s z m hm))
  have hf : (fun t : ℝ => weight s (fun k => t*z k) j) =
      fun t => Real.exp (t*(z j-z m))/relativeSum s z m t := by
    funext t
    exact scaled_weight_relative s z m j t ⟨m,hm⟩
  rw [hf]
  exact h

theorem maxCount_unique {I : Type} (s : Finset I) (z : I → ℝ)
    (m : I) (hm : m ∈ s) (hstrict : ∀ j ∈ s, j ≠ m → z j < z m) :
    maxCount s z m = 1 := by
  classical
  unfold maxCount
  rw [Finset.sum_eq_single m]
  · simp [maxIndicator]
  · intro j hj hne
    simp [maxIndicator, ne_of_lt (hstrict j hj hne)]
  · intro h
    exact False.elim (h hm)

theorem softmax_unique_limit {I : Type} [DecidableEq I] (s : Finset I) (z : I → ℝ)
    (m j : I) (hm : m ∈ s) (hj : j ∈ s)
    (hstrict : ∀ k ∈ s, k ≠ m → z k < z m) :
    Tendsto (fun t : ℝ => weight s (fun k => t*z k) j) atTop
      (𝓝 (if j = m then 1 else 0)) := by
  classical
  have hmax : ∀ k ∈ s, z k ≤ z m := by
    intro k hk
    by_cases he : k = m
    · simp [he]
    · exact le_of_lt (hstrict k hk he)
  have h := softmax_maxima_limit s z m j hm hj hmax
  rw [maxCount_unique s z m hm hstrict, div_one] at h
  by_cases he : j = m
  · simpa [he, maxIndicator] using h
  · simpa [he, maxIndicator, ne_of_lt (hstrict j hj he)] using h

theorem equal_logits_half (a : ℝ) (j : Fin 2) :
    weight Finset.univ (fun _ : Fin 2 => a) j = 1/2 := by
  unfold weight normalizer
  rw [Fin.sum_univ_two]
  field_simp [Real.exp_ne_zero] <;> ring

-- d=1: scalar Q=K=B have operator norm |B|, but equal input values
-- give equal logits B², so both attention weights are exactly 1/2 for any B.
theorem large_matrix_tie (B : ℝ) (i j : Fin 2) :
    logit (fun _ _ : Fin 1 => B) (fun _ _ : Fin 1 => B)
      (fun _ _ => 1) i j = B^2 ∧
    weight (keys .encoder i)
      (logit (fun _ _ : Fin 1 => B) (fun _ _ : Fin 1 => B)
        (fun _ _ => 1) i) j = 1/2 := by
  have hz (k : Fin 2) : logit (fun _ _ : Fin 1 => B) (fun _ _ : Fin 1 => B)
      (fun _ _ => 1) i k = B^2 := by
    simp [logit, matVec, dot, Fin.sum_univ_one, pow_two]
  refine ⟨hz j, ?_⟩
  simp only [keys]
  have he : logit (fun _ _ : Fin 1 => B) (fun _ _ : Fin 1 => B)
      (fun _ _ => 1) i = fun _ => B^2 := funext hz
  rw [he]
  exact equal_logits_half _ _


-- Explicit quotient rule in the form printed in (19).
theorem mean_deriv_quotient {I : Type} (s : Finset I)
    (a : I → ℝ → ℝ) (x da : I → ℝ)
    (ha : ∀ j ∈ s, HasDerivAt (a j) (da j) 0)
    (hn : (∑ j ∈ s, a j 0) ≠ 0) :
    HasDerivAt (fun t => mean s (fun j => a j t) x)
      ((∑ j ∈ s, da j*x j)/(∑ j ∈ s, a j 0) -
        ((∑ j ∈ s, da j)/(∑ j ∈ s, a j 0)^2) *
          (∑ j ∈ s, a j 0*x j)) 0 := by
  have h := mean_deriv_fixed s a x da ha hn
  have he :
      (∑ j ∈ s, da j*(x j-mean s (fun j => a j 0) x)) /
        (∑ j ∈ s, a j 0) =
      (∑ j ∈ s, da j*x j)/(∑ j ∈ s, a j 0) -
        ((∑ j ∈ s, da j)/(∑ j ∈ s, a j 0)^2) *
          (∑ j ∈ s, a j 0*x j) := by
    rw [centered_sum]
    unfold mean
    field_simp [hn] <;> ring
  rw [he] at h
  exact h

def layerCurve {d : Nat} (Q K : ℝ → Mat d)
    (φ : ℝ × (Vec d × Vec d) → Vec d) (t : ℝ) : Layer d :=
  { Q := Q t, K := K t, phi := fun V W => φ (t,(V,W)) }

noncomputable def movingAttentionRate {n d : Nat} (mode : MaskKind)
    (L : Layer d) (dQ dK : Mat d) (v dv : Seq (Vec d) n) (i : Fin n) : Vec d :=
  fun k => ∑ j ∈ keys mode i, weight (keys mode i) (logit L.Q L.K v i) j *
    (movingLogitRate L.Q L.K dQ dK v dv i j *
      (v j k-attention mode L v i k) + dv j k)

theorem attention_deriv_moving {n d : Nat} (mode : MaskKind)
    (Q K : ℝ → Mat d) (φ : ℝ × (Vec d × Vec d) → Vec d)
    (v : ℝ → Seq (Vec d) n) (dQ dK : Mat d) (dv : Seq (Vec d) n)
    (i : Fin n) (k : Fin d)
    (hQ : ∀ a b, HasDerivAt (fun t => Q t a b) (dQ a b) 0)
    (hK : ∀ a b, HasDerivAt (fun t => K t a b) (dK a b) 0)
    (hv : ∀ a b, HasDerivAt (fun t => v t a b) (dv a b) 0) :
    HasDerivAt (fun t => attention mode (layerCurve Q K φ t) (v t) i k)
      (movingAttentionRate mode (layerCurve Q K φ 0) dQ dK (v 0) dv i k) 0 := by
  have h := softmax_mean_deriv_moving (keys mode i)
    (fun j t => logit (Q t) (K t) (v t) i j) (fun j t => v t j k)
    (fun j => movingLogitRate (Q 0) (K 0) dQ dK (v 0) dv i j) (fun j => dv j k)
    (keys_nonempty mode i)
    (fun j _ => logit_deriv_moving Q K v dQ dK dv i j hQ hK hv)
    (fun j _ => hv j k)
  have he (t : ℝ) : attention mode (layerCurve Q K φ t) (v t) i k =
      mean (keys mode i) (fun j => Real.exp (logit (Q t) (K t) (v t) i j))
        (fun j => v t j k) :=
    attention_mean mode (layerCurve Q K φ t) (v t) i k
  have hf : (fun t => attention mode (layerCurve Q K φ t) (v t) i k) =
      fun t => mean (keys mode i)
        (fun j => Real.exp (logit (Q t) (K t) (v t) i j)) (fun j => v t j k) :=
    funext he
  rw [hf]
  unfold movingAttentionRate
  change HasDerivAt _ (∑ j ∈ keys mode i,
    weight (keys mode i) (logit (Q 0) (K 0) (v 0) i) j *
    (movingLogitRate (Q 0) (K 0) dQ dK (v 0) dv i j *
      (v 0 j k-attention mode (layerCurve Q K φ 0) (v 0) i k) + dv j k)) 0
  rw [he 0]
  exact h

theorem attention_vector_deriv {n d : Nat} (mode : MaskKind)
    (Q K : ℝ → Mat d) (φ : ℝ × (Vec d × Vec d) → Vec d)
    (v : ℝ → Seq (Vec d) n) (dQ dK : Mat d) (dv : Seq (Vec d) n)
    (i : Fin n)
    (hQ : ∀ a b, HasDerivAt (fun t => Q t a b) (dQ a b) 0)
    (hK : ∀ a b, HasDerivAt (fun t => K t a b) (dK a b) 0)
    (hv : ∀ a b, HasDerivAt (fun t => v t a b) (dv a b) 0) :
    HasDerivAt (fun t => attention mode (layerCurve Q K φ t) (v t) i)
      (movingAttentionRate mode (layerCurve Q K φ 0) dQ dK (v 0) dv i) 0 := by
  apply hasDerivAt_pi.2
  intro k
  exact attention_deriv_moving mode Q K φ v dQ dK dv i k hQ hK hv

-- (22) now directly instantiates the verified S2 applyLayer.
theorem applyLayer_deriv_moving {n d : Nat} (mode : MaskKind)
    (Q K : ℝ → Mat d) (φ : ℝ × (Vec d × Vec d) → Vec d)
    (v : ℝ → Seq (Vec d) n) (dQ dK : Mat d) (dv : Seq (Vec d) n)
    (i : Fin n) (D : (ℝ × (Vec d × Vec d)) →L[ℝ] Vec d)
    (hQ : ∀ a b, HasDerivAt (fun t => Q t a b) (dQ a b) 0)
    (hK : ∀ a b, HasDerivAt (fun t => K t a b) (dK a b) 0)
    (hv : ∀ a, HasDerivAt (fun t => v t a) (dv a) 0)
    (hφ : HasFDerivAt φ D
      (0,(attention mode (layerCurve Q K φ 0) (v 0) i,v 0 i))) :
    HasDerivAt (fun t => applyLayer mode (layerCurve Q K φ t) (v t) i)
      (D (1,(0,0)) +
        D (0,(movingAttentionRate mode (layerCurve Q K φ 0) dQ dK (v 0) dv i,0)) +
        D (0,(0,dv i))) 0 := by
  have hvCoord : ∀ a b, HasDerivAt (fun t => v t a b) (dv a b) 0 :=
    fun a b => (hasDerivAt_pi.1 (hv a)) b
  have hV := attention_vector_deriv mode Q K φ v dQ dK dv i hQ hK hvCoord
  exact nonlinear_deriv_moving φ D
    (fun t => attention mode (layerCurve Q K φ t) (v t) i) (fun t => v t i)
    (movingAttentionRate mode (layerCurve Q K φ 0) dQ dK (v 0) dv i)
    (dv i) hφ hV (hv i)

-- Connect the abstract induction to actual S2 layer lists.
theorem curveStack_applyStack {n d : Nat} (mode : MaskKind)
    (layers : List (ℝ → Layer d)) (v : ℝ → Seq (Vec d) n) (t : ℝ) :
    curveStack (layers.map (fun L p => applyLayer mode (L p.1) p.2)) v t =
      applyStack mode (layers.map (fun L => L t)) (v t) := by
  induction layers generalizing v with
  | nil => rfl
  | cons L ls ih =>
    exact ih (fun r => applyLayer mode (L r) (v r))

theorem applyStack_deriv {n d : Nat} (mode : MaskKind)
    (layers : List (ℝ → Layer d)) (v : ℝ → Seq (Vec d) n)
    (dv out : Seq (Vec d) n)
    (h : StackLinearization
      (layers.map (fun L p => applyLayer mode (L p.1) p.2)) v dv out)
    (hv : HasDerivAt v dv 0) :
    HasDerivAt (fun t => applyStack mode (layers.map (fun L => L t)) (v t)) out 0 := by
  have hf : curveStack (layers.map (fun L p => applyLayer mode (L p.1) p.2)) v =
      fun t => applyStack mode (layers.map (fun L => L t)) (v t) :=
    funext (curveStack_applyStack mode layers v)
  have hd := stack_deriv h hv
  rw [hf] at hd
  exact hd

end LTIntRelease.Propagation
