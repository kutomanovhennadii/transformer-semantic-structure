/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Core

namespace LTIntRelease
open scoped BigOperators

noncomputable def dot {d : Nat} (v w : Vec d) : ℝ :=
  ∑ i, v i * w i

noncomputable def normSq {d : Nat} (v : Vec d) : ℝ := dot v v

theorem normSq_nonneg {d : Nat} (v : Vec d) : 0 ≤ normSq v := by
  unfold normSq dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

noncomputable def matVec {d : Nat} (A : Mat d) (v : Vec d) :
    Vec d := fun i => ∑ j, A i j * v j

noncomputable def scaleMat {d : Nat} (a : ℝ) (A : Mat d) :
    Mat d := fun i j => a * A i j

theorem matVec_scale {d : Nat} (a : ℝ) (A : Mat d) (v : Vec d) :
    matVec (scaleMat a A) v = fun i => a * matVec A v i := by
  funext i
  unfold matVec scaleMat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_scale_left {d : Nat} (a : ℝ) (v w : Vec d) :
    dot (fun i => a*v i) w = a*dot v w := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def logit {n d : Nat} (Q K : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) : ℝ :=
  dot (matVec Q (v i)) (matVec K (v j))

theorem logit_scale {n d : Nat} (a : ℝ) (Q K : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) :
    logit (scaleMat a Q) K v i j = a*logit Q K v i j := by
  unfold logit
  rw [matVec_scale, dot_scale_left]

inductive MaskKind where
  | encoder
  | decoder
  deriving DecidableEq

def keys {n : Nat} (mode : MaskKind) (i : Fin n) : Finset (Fin n) :=
  match mode with
  | .encoder => Finset.univ
  | .decoder => Finset.univ.filter (fun j => j ≤ i)

theorem keys_nonempty {n : Nat} (mode : MaskKind) (i : Fin n) :
    (keys mode i).Nonempty := by
  refine ⟨i, ?_⟩
  cases mode <;> simp [keys]

theorem decoder_key_iff {n : Nat} (i j : Fin n) :
    j ∈ keys .decoder i ↔ j ≤ i := by
  simp [keys]

noncomputable def normalizer {I : Type} (s : Finset I)
    (z : I → ℝ) : ℝ := ∑ j ∈ s, Real.exp (z j)

noncomputable def weight {I : Type} (s : Finset I)
    (z : I → ℝ) (j : I) : ℝ := Real.exp (z j) / normalizer s z

theorem normalizer_pos {I : Type} (s : Finset I) (z : I → ℝ)
    (hs : s.Nonempty) : 0 < normalizer s z := by
  unfold normalizer
  exact Finset.sum_pos (fun j _ => Real.exp_pos (z j)) hs

theorem weight_pos {I : Type} (s : Finset I) (z : I → ℝ)
    (hs : s.Nonempty) (j : I) : 0 < weight s z j :=
  div_pos (Real.exp_pos _) (normalizer_pos s z hs)

theorem weight_sum {I : Type} (s : Finset I) (z : I → ℝ)
    (hs : s.Nonempty) : (∑ j ∈ s, weight s z j) = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (normalizer_pos s z hs))

structure Layer (d : Nat) where
  Q : Mat d
  K : Mat d
  phi : Vec d → Vec d → Vec d

noncomputable def attention {n d : Nat} (mode : MaskKind)
    (layer : Layer d) (v : Seq (Vec d) n) (i : Fin n) : Vec d :=
  fun k => ∑ j ∈ keys mode i,
    weight (keys mode i) (logit layer.Q layer.K v i) j * v j k

noncomputable def applyLayer {n d : Nat} (mode : MaskKind)
    (layer : Layer d) (v : Seq (Vec d) n) : Seq (Vec d) n :=
  fun i => layer.phi (attention mode layer v i) (v i)

noncomputable def applyStack {n d : Nat} (mode : MaskKind)
    (layers : List (Layer d)) (v : Seq (Vec d) n) :
    Seq (Vec d) n := layers.foldl (fun a l => applyLayer mode l a) v

structure ModelFamily (T : Type) (d : Nat) where
  Param : Type
  embed : Param → Embedding T d
  layers : Param → List (Layer d)
  mode : MaskKind
  depth : Nat
  depth_fixed : ∀ p, (layers p).length = depth

-- The common family fixes the form; close is a closeness relation on
-- parameters chosen explicitly by the researcher, not derived from the paper.
def A1 {T : Type} {d : Nat} (F : ModelFamily T d)
    (close : F.Param → F.Param → Prop) (ideal eff : F.Param) : Prop :=
  close ideal eff

noncomputable def stackOutput {T : Type} {d : Nat}
    (F : ModelFamily T d) (p : F.Param) (s : List T) : Vec d :=
  if h : 0 < s.length then
    applyStack F.mode (F.layers p) (F.embed p s.length (fun i => s.get i))
      ⟨s.length-1, by omega⟩
  else 0

-- 0 on the empty prefix is our technical continuation.
-- The theorems about the paper use nonempty inputs.
noncomputable def predict {T : Type} {d : Nat}
    (F : ModelFamily T d) (decode : Vec d → T)
    (p : F.Param) : Predictor T := fun s => decode (stackOutput F p s)

theorem predict_composition {T : Type} {d : Nat}
    (F : ModelFamily T d) (decode : Vec d → T)
    (p : F.Param) (s : List T) :
    predict F decode p s = decode (stackOutput F p s) := rfl

noncomputable def errorVec {T : Type} {d : Nat}
    (F : ModelFamily T d) (ideal eff : F.Param) (s : List T) : Vec d :=
  stackOutput F eff s - stackOutput F ideal s

noncomputable def modelErrorSq {T : Type} {d : Nat}
    (F : ModelFamily T d) (ideal eff : F.Param) (s : List T) : ℝ :=
  normSq (errorVec F ideal eff s)

theorem modelErrorSq_nonneg {T : Type} {d : Nat}
    (F : ModelFamily T d) (ideal eff : F.Param) (s : List T) :
    0 ≤ modelErrorSq F ideal eff s :=
  normSq_nonneg _

noncomputable def distSq {d : Nat} (a b : Vec d) : ℝ := normSq (a-b)

def Nearest {T : Type} {d : Nat} (e : T → Vec d)
    (decode : Vec d → T) : Prop :=
  ∀ w t, distSq w (e (decode w)) ≤ distSq w (e t)

theorem decode_unique_nearest {T : Type} {d : Nat} (e : T → Vec d)
    (decode : Vec d → T) (w : Vec d) (t : T)
    (hn : Nearest e decode)
    (hu : ∀ u, u ≠ t → distSq w (e t) < distSq w (e u)) :
    decode w = t := by
  by_contra h
  exact (not_lt_of_ge (hn w t)) (hu (decode w) h)

-- If all distance estimates change by at most δ, a margin >2δ
-- preserves the unique winner. This is not the statement A2 iff.
theorem score_margin_stable {T : Type} (a b : T → ℝ) (t : T)
    (δ : ℝ) (h : ∀ u, |b u-a u| ≤ δ)
    (gap : ∀ u, u ≠ t → a t+2*δ < a u) :
    ∀ u, u ≠ t → b t < b u := by
  intro u hu
  have ht := (abs_le.mp (h t)).2
  have hl := (abs_le.mp (h u)).1
  linarith [gap u hu]

-- An equal error norm can lead to a different choice.
-- Reference embedding 0, competitor 2; deviations ±3/2.
theorem radial_threshold_counterexample :
    ((3/2 : ℝ)^2 = (-3/2 : ℝ)^2) ∧
    ((3/2 : ℝ)-2)^2 < (3/2 : ℝ)^2 ∧
    (-3/2 : ℝ)^2 < ((-3/2 : ℝ)-2)^2 := by
  norm_num

noncomputable def outputWeight {T : Type} [Fintype T] {d : Nat}
    (emb : T → Vec d) (β : ℝ) (w : Vec d) (t : T) : ℝ :=
  weight Finset.univ (fun u => β * dot w (emb u)) t

theorem outputWeight_sum {T : Type} [Fintype T] [Nonempty T] {d : Nat}
    (emb : T → Vec d) (β : ℝ) (w : Vec d) :
    (∑ t, outputWeight emb β w t) = 1 := by
  classical
  exact weight_sum Finset.univ (fun u => β*dot w (emb u))
    Finset.univ_nonempty

theorem weight_odds {I : Type} (s : Finset I) (z : I → ℝ)
    (hs : s.Nonempty) (i j : I) :
    weight s z i / weight s z j = Real.exp (z i-z j) := by
  rw [Real.exp_sub]
  unfold weight
  have hz := ne_of_gt (normalizer_pos s z hs)
  have hj := ne_of_gt (Real.exp_pos (z j))
  field_simp [hz, hj] <;> ring

-- Scaling all logits by the same coefficient.
theorem scaled_attention_weight {n d : Nat} (a : ℝ)
    (Q K : Mat d) (v : Seq (Vec d) n) (mode : MaskKind)
    (i j : Fin n) :
    weight (keys mode i) (logit (scaleMat a Q) K v i) j =
    weight (keys mode i) (fun k => a * logit Q K v i k) j := by
  have h : logit (scaleMat a Q) K v i =
      (fun k => a * logit Q K v i k) := by
    funext k
    exact logit_scale a Q K v i k
  rw [h]

theorem scaled_attention_sqrt {n d : Nat}
    (Q K : Mat d) (v : Seq (Vec d) n) (mode : MaskKind)
    (i j : Fin n) :
    weight (keys mode i) (logit (scaleMat (1/Real.sqrt (d : ℝ)) Q) K v i) j =
    weight (keys mode i) (fun k => (1/Real.sqrt (d : ℝ)) * logit Q K v i k) j :=
  scaled_attention_weight _ Q K v mode i j

theorem dot_sub_right {d : Nat} (w u v : Vec d) :
    dot w (u-v) = dot w u - dot w v := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (u i-v i) = w i*u i - w i*v i
  ring

theorem dot_add_left {d : Nat} (w e v : Vec d) :
    dot (w+e) v = dot w v + dot e v := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (w i+e i)*v i = w i*v i + e i*v i
  ring

theorem output_odds {T : Type} [Fintype T] [Nonempty T] {d : Nat}
    (emb : T → Vec d) (β : ℝ) (w : Vec d) (i j : T) :
    outputWeight emb β w i / outputWeight emb β w j =
      Real.exp (β * dot w (emb i-emb j)) := by
  classical
  unfold outputWeight
  rw [weight_odds Finset.univ _ Finset.univ_nonempty]
  rw [dot_sub_right]
  congr 1
  ring

theorem perturbed_output_odds {T : Type} [Fintype T] [Nonempty T]
    {d : Nat} (emb : T → Vec d) (β : ℝ) (w e : Vec d) (i j : T) :
    outputWeight emb β (w+e) i / outputWeight emb β (w+e) j =
      Real.exp (β * (dot w (emb i-emb j) + dot e (emb i-emb j))) := by
  rw [output_odds, dot_add_left]

-- Concrete one-dimensional logits for the embeddings 0 and 2.
-- These are ratios of probabilities, not the probabilities themselves.
theorem odds_direction_counterexample :
    Real.exp ((1:ℝ)*(3/2)*(0-2)) ≠
      Real.exp ((1:ℝ)*(-3/2)*(0-2)) := by
  apply ne_of_lt
  apply Real.exp_lt_exp.mpr
  norm_num

theorem odds_temperature_counterexample :
    Real.exp ((0:ℝ)*1*(0-2)) ≠ Real.exp ((1:ℝ)*1*(0-2)) := by
  apply ne_of_gt
  apply Real.exp_lt_exp.mpr
  norm_num

-- For equal norms of the token vectors, the nearest one in
-- the Euclidean metric coincides with the maximal dot product.
theorem distSq_expand {d : Nat} (w u : Vec d) :
    distSq w u = normSq w + normSq u - 2*dot w u := by
  unfold distSq normSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (w i-u i)*(w i-u i) =
    w i*w i + u i*u i - 2*(w i*u i)
  ring

theorem nearest_iff_larger_dot {d : Nat} (w u v : Vec d)
    (h : normSq u = normSq v) :
    distSq w u ≤ distSq w v ↔ dot w v ≤ dot w u := by
  rw [distSq_expand, distSq_expand, h]
  constructor <;> intro h' <;> linarith

-- We do not assume that every finite vocabulary comes with a ready
-- argmin: we state a checkable existence obligation.
def NearestExists : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (d : Nat)
    (e : T → Vec d), ∃ decode : Vec d → T, Nearest e decode

-- If a common decoder is given, closeness of parameters does not mean
-- equality of all outputs without additional conditions.
def SharedFamilySameTrace : Prop :=
  ∀ (T : Type) (d : Nat) (F : ModelFamily T d)
    (decode : Vec d → T) (p q : F.Param),
    ∀ s, predict F decode p s = predict F decode q s

-- A1 does NOT assert SharedFamilySameTrace. A separate counterexample
-- must use parameters of the common family that are actually constructed.
-- A finite nonempty candidate set has a minimizer.
theorem finite_minimizer {I : Type} (s : Finset I)
    (f : I → ℝ) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, f i ≤ f j := by
  classical
  exact Finset.exists_min_image s f hs

theorem nearest_exists : NearestExists := by
  classical
  intro T _ _ d e
  have h : ∀ w : Vec d, ∃ t : T, ∀ u : T,
      distSq w (e t) ≤ distSq w (e u) := by
    intro w
    obtain ⟨t, _, ht⟩ := finite_minimizer
      (Finset.univ : Finset T) (fun u => distSq w (e u))
      Finset.univ_nonempty
    exact ⟨t, fun u => ht u (Finset.mem_univ u)⟩
  exact ⟨fun w => Classical.choose (h w),
    fun w u => Classical.choose_spec (h w) u⟩

-- An explicit common family with different trajectories.
-- d=1, depth 0, nonempty prefix; this is a counterexample
-- to a universal conclusion drawn from the common form of the architecture alone.
noncomputable def simpleFamily : ModelFamily Bool 1 where
  Param := Bool
  embed := fun p n _ _ _ => if p = true ∧ n = 1 then 1 else 0
  layers := fun _ => []
  mode := .decoder
  depth := 0
  depth_fixed := by intro p; rfl

noncomputable def simpleDecode (v : Vec 1) : Bool := by
  classical
  exact if v 0 > (1/2 : ℝ) then true else false

theorem common_family_counterexample : ¬ SharedFamilySameTrace := by
  intro h
  have he := h Bool 1 simpleFamily simpleDecode false true [false]
  norm_num [predict, stackOutput, simpleFamily, applyStack, simpleDecode] at he
  dsimp only [simpleFamily] at he
  norm_num at he

-- Contract for a full Euclidean margin: the distance
-- is defined through sqrt of our coordinate norm.
noncomputable def euclideanDist {d : Nat} (a b : Vec d) : ℝ :=
  Real.sqrt (distSq a b)

def EuclideanMargin : Prop :=
  ∀ (T : Type) (d : Nat) (e : T → Vec d)
    (decode : Vec d → T) (w₀ w : Vec d) (t : T),
    Nearest e decode →
    (∀ u, u ≠ t → 2 * euclideanDist w w₀ <
      euclideanDist w₀ (e u) - euclideanDist w₀ (e t)) →
    decode w = t

-- Coordinate proof of Cauchy–Schwarz and the triangle inequality.
theorem dot_symm_arch {d : Nat} (u v : Vec d) : dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_scale_right {d : Nat} (a : ℝ) (u v : Vec d) :
    dot u (fun i => a*v i) = a*dot u v := by
  rw [dot_symm_arch u (fun i => a*v i), dot_scale_left, dot_symm_arch v u]

theorem normSq_scale {d : Nat} (a : ℝ) (u : Vec d) :
    normSq (fun i => a*u i) = a^2*normSq u := by
  unfold normSq
  rw [dot_scale_left, dot_scale_right]
  ring

theorem normSq_zero_vector {d : Nat} (u : Vec d)
    (h : normSq u = 0) : u = 0 := by
  funext i
  have hi : u i*u i ≤ normSq u := by
    unfold normSq dot
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j))
      (Finset.mem_univ i)
  rw [h] at hi
  have hz : u i*u i = 0 := le_antisymm hi (mul_self_nonneg _)
  change u i = 0
  rcases mul_eq_zero.mp hz with hh | hh <;> exact hh

theorem dot_sq_le_normSq {d : Nat} (u v : Vec d) :
    dot u v ^ 2 ≤ normSq u*normSq v := by
  by_cases hu : normSq u = 0
  · rw [normSq_zero_vector u hu]
    simp [dot, normSq]
  · have hp : 0 < normSq u :=
      lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
    let A := normSq u
    let B := dot u v
    have hn : 0 ≤ distSq (fun i => A*v i) (fun i => B*u i) :=
      normSq_nonneg _
    rw [distSq_expand, normSq_scale, normSq_scale, dot_scale_left,
      dot_scale_right, dot_symm_arch v u] at hn
    have hA : 0 < A := hp
    have h : 0 ≤ A*(A*normSq v-B^2) := by
      change 0 ≤ A^2*normSq v+B^2*A-2*(A*(B*B)) at hn
      nlinarith [hn]
    have hnon : 0 ≤ A*normSq v-B^2 := by
      by_contra! hneg
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hA hneg)
    exact sub_nonneg.mp hnon

theorem normSq_add {d : Nat} (u v : Vec d) :
    normSq (u+v) = normSq u+normSq v+2*dot u v := by
  unfold normSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (u i+v i)*(u i+v i) =
    u i*u i+v i*v i+2*(u i*v i)
  ring

theorem sqrt_norm_triangle {d : Nat} (u v : Vec d) :
    Real.sqrt (normSq (u+v)) ≤
      Real.sqrt (normSq u)+Real.sqrt (normSq v) := by
  let A := Real.sqrt (normSq u)
  let B := Real.sqrt (normSq v)
  let C := Real.sqrt (normSq (u+v))
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  have ha2 : A^2 = normSq u := Real.sq_sqrt (normSq_nonneg u)
  have hb2 : B^2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
  have hc2 : C^2 = normSq (u+v) := Real.sq_sqrt (normSq_nonneg (u+v))
  have hcs := dot_sq_le_normSq u v
  have hp : 0 ≤ A*B := mul_nonneg ha hb
  have hab2 : (A*B)^2 = normSq u*normSq v := by
    rw [mul_pow, ha2, hb2]
  have hdot : dot u v ≤ A*B := by
    by_contra! h
    have hpos : 0 < (dot u v-A*B)*(dot u v+A*B) :=
      mul_pos (sub_pos.mpr h) (by linarith)
    nlinarith [hpos, hcs, hab2]
  change C ≤ A+B
  by_contra! h
  have hpos : 0 < (C-(A+B))*(C+(A+B)) :=
    mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith [hpos, hc2, ha2, hb2, normSq_add u v, hdot]

theorem euclidean_dist_symm {d : Nat} (a b : Vec d) :
    euclideanDist a b = euclideanDist b a := by
  unfold euclideanDist
  rw [distSq_expand, distSq_expand, dot_symm_arch a b]
  congr 1
  ring

theorem euclidean_dist_triangle {d : Nat} (a b c : Vec d) :
    euclideanDist a c ≤ euclideanDist a b+euclideanDist b c := by
  have h : a-c = (a-b)+(b-c) := by
    funext i
    change a i-c i = a i-b i+(b i-c i)
    ring
  unfold euclideanDist distSq
  rw [h]
  exact sqrt_norm_triangle (a-b) (b-c)

theorem euclidean_margin : EuclideanMargin := by
  intro T d e decode w₀ w t hn hgap
  by_contra hwrong
  have h1 := euclidean_dist_triangle w w₀ (e t)
  have h2 := euclidean_dist_triangle w₀ w (e (decode w))
  rw [euclidean_dist_symm w₀ w] at h2
  have hstrict : euclideanDist w (e t) < euclideanDist w (e (decode w)) := by
    linarith [hgap (decode w) hwrong]
  have hle : euclideanDist w (e (decode w)) ≤ euclideanDist w (e t) :=
    Real.sqrt_le_sqrt (hn w t)
  exact (not_lt_of_ge hle) hstrict
-- M-085: forbidden keys have zero weight, rather than an
-- unnormalized positive weight outside the summation domain.
noncomputable def maskedWeight {n : Nat} (mode : MaskKind) (i : Fin n)
    (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ keys mode i then weight (keys mode i) z j else 0

theorem maskedWeight_forbidden {n : Nat} (i j : Fin n)
    (z : Fin n → ℝ) (h : i < j) :
    maskedWeight .decoder i z j = 0 := by
  unfold maskedWeight
  rw [if_neg]
  exact fun hj => (not_le_of_gt h) ((decoder_key_iff i j).mp hj)

theorem maskedWeight_sum {n : Nat} (mode : MaskKind) (i : Fin n)
    (z : Fin n → ℝ) : (∑ j ∈ keys mode i, maskedWeight mode i z j) = 1 := by
  calc
    (∑ j ∈ keys mode i, maskedWeight mode i z j) =
        ∑ j ∈ keys mode i, weight (keys mode i) z j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [maskedWeight, hj]
    _ = 1 := weight_sum _ _ (keys_nonempty mode i)

theorem maskedWeight_nonneg {n : Nat} (mode : MaskKind) (i j : Fin n)
    (z : Fin n → ℝ) : 0 ≤ maskedWeight mode i z j := by
  unfold maskedWeight
  split
  · exact (weight_pos _ _ (keys_nonempty mode i) j).le
  · exact le_rfl

-- M-094: a positive inverse temperature preserves the order of the
-- deterministic argmax, but not the probabilities themselves (31).
theorem positive_temperature_order (a b β : ℝ) (hβ : 0 < β) :
    Real.exp (β*a) ≤ Real.exp (β*b) ↔ a ≤ b := by
  rw [Real.exp_le_exp]
  exact mul_le_mul_left hβ

-- M-091: composition of layers and a nonempty last index.
theorem stack_nil {n d : Nat} (mode : MaskKind) (v : Seq (Vec d) n) :
    applyStack mode [] v = v := rfl

theorem stack_cons {n d : Nat} (mode : MaskKind)
    (l : Layer d) (ls : List (Layer d)) (v : Seq (Vec d) n) :
    applyStack mode (l::ls) v = applyStack mode ls (applyLayer mode l v) := rfl

-- Counterexample for an arbitrarily small difference of the real
-- parameter, with positive depth and a common output decoder.
-- This is a subfamily of the abstract architecture (15), not a model
-- of an arbitrary LLM. phi preserves the current vector, ignoring attention.
noncomputable def boundaryFamily : ModelFamily Bool 1 where
  Param := ℝ
  embed := fun p n _ _ _ => if n = 1 then (1/2 : ℝ)+p else 0
  layers := fun _ => [{Q := 0, K := 0, phi := fun _ v => v}]
  mode := .decoder
  depth := 1
  depth_fixed := by intro p; rfl

theorem boundaryFamily_vector (p : ℝ) :
    stackOutput boundaryFamily p [false] = fun _ => (1/2 : ℝ)+p := by
  funext i
  simp [stackOutput, boundaryFamily, applyStack, applyLayer]

theorem boundaryFamily_negative (p : ℝ) (hp : p < 0) :
    predict boundaryFamily simpleDecode p [false] = false := by
  unfold predict
  rw [boundaryFamily_vector]
  unfold simpleDecode
  have h : ¬ (1/2 : ℝ) < 1/2+p := by linarith
  simp [h]
  linarith

theorem boundaryFamily_positive (p : ℝ) (hp : 0 < p) :
    predict boundaryFamily simpleDecode p [false] = true := by
  unfold predict
  rw [boundaryFamily_vector]
  unfold simpleDecode
  have h : (1/2 : ℝ) < 1/2+p := by linarith
  simp [h]
  linarith

theorem arbitrarily_close_different_output (δ : ℝ) (hδ : 0 < δ) :
    ∃ p q : ℝ, |p-q| < δ ∧
      predict boundaryFamily simpleDecode p [false] ≠
        predict boundaryFamily simpleDecode q [false] := by
  refine ⟨-δ/4, δ/4, ?_, ?_⟩
  · rw [abs_of_neg (by linarith : -δ/4-δ/4 < 0)]
    linarith
  · rw [boundaryFamily_negative _ (by linarith),
        boundaryFamily_positive _ (by linarith)]
    decide

-- M-087: the common factor can also be absorbed into K.
theorem logit_scale_key {n d : Nat} (a : ℝ) (Q K : Mat d)
    (v : Seq (Vec d) n) (i j : Fin n) :
    logit Q (scaleMat a K) v i j = a * logit Q K v i j := by
  unfold logit
  rw [matVec_scale, dot_scale_right]

theorem scaled_attention_key {n d : Nat} (a : ℝ)
    (Q K : Mat d) (v : Seq (Vec d) n) (mode : MaskKind)
    (i j : Fin n) :
    weight (keys mode i) (logit Q (scaleMat a K) v i) j =
      weight (keys mode i) (fun k => a * logit Q K v i k) j := by
  have h : logit Q (scaleMat a K) v i =
      (fun k => a * logit Q K v i k) := by
    funext k
    exact logit_scale_key a Q K v i k
  rw [h]

end LTIntRelease
