/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyDenseBlockStability

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps AnchorSimulation DenseDecoder

open scoped BigOperators

noncomputable section

-- Same SiLU forward function; sharper certified radius/lip only.

theorem index_silu_absolute_bound (x : ℝ) : |siluValue x|≤|x| := by
  unfold siluValue
  rw [abs_div,abs_of_pos (by positivity : 0<1+Real.exp (-x))]
  apply (div_le_iff₀ (by positivity : 0<1+Real.exp (-x))).mpr
  have h := mul_nonneg (abs_nonneg x) (Real.exp_pos (-x)).le
  nlinarith

def polynomialSilu {I : Type*} [Fintype I] (f : Scalar I) : Scalar I where
  eval := fun x=>siluValue (f.eval x)
  radius := f.radius
  lip := fun R=>(1+f.radius R/4)*f.lip R
  radius_nonneg := f.radius_nonneg
  lip_nonneg := fun R h=>mul_nonneg (by linarith [f.radius_nonneg R h]) (f.lip_nonneg R h)
  bounded := fun R h x hx=>(index_silu_absolute_bound _).trans (f.bounded R h x hx)
  delta := by
    intro R h x y hx hy
    have H := index_silu_bounded_lipschitz (f.eval x) (f.eval y) (f.radius R)
      (f.bounded R h y hy)
    exact H.trans ((mul_le_mul_of_nonneg_left (f.delta R h x y hx hy)
      (by linarith [f.radius_nonneg R h])).trans_eq (by ring))

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem polynomial_silu_eval_exact {I : Type*} [Fintype I] (f : Scalar I)
    (x : LocalMaps.Vec I) : (polynomialSilu f).eval x=(silu f).eval x := by
  rw [silu_eval]
  rfl

def polynomialSwiGLU {I J K : Type*} [Fintype I] [Fintype J]
    (gate up : LocalMap I J) (down : LocalMap J K) : LocalMap I K :=
  compose down (fun j=>mul (polynomialSilu (gate j)) (up j))

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem polynomial_swiglu_eval_exact {I J K : Type*} [Fintype I] [Fintype J]
    (gate up : LocalMap I J) (down : LocalMap J K) (x : LocalMaps.Vec I) :
    evalMap (polynomialSwiGLU gate up down) x=evalMap (swiglu gate up down) x := by
  unfold polynomialSwiGLU swiglu
  have h : evalMap (fun j=>mul (polynomialSilu (gate j)) (up j)) x=
      evalMap (fun j=>mul (silu (gate j)) (up j)) x := by
    funext j
    change (polynomialSilu (gate j)).eval x*(up j).eval x=
      (silu (gate j)).eval x*(up j).eval x
    rw [polynomial_silu_eval_exact]
  funext k
  change (down k).eval (evalMap _ x)=(down k).eval (evalMap _ x)
  rw [h]

theorem polynomial_affine_radius {I J : Type*} [Fintype I] [Fintype J]
    (W : J→I→ℝ) (b : J→ℝ) (R : ℝ) :
    mapRadius (affine W b) R=∑ j, (|b j|+∑ i,|W j i| *R) := by
  simp [mapRadius,affine,add,constant,sum,scale,mul,coord]

theorem polynomial_affine_lip {I J : Type*} [Fintype I] [Fintype J]
    (W : J→I→ℝ) (b : J→ℝ) (R : ℝ) :
    mapLip (affine W b) R=∑ j,∑ i,|W j i| := by
  simp [mapLip,affine,add,constant,sum,scale,mul,coord]

theorem polynomial_affine_envelope {I J : Type*} [Fintype I] [Fintype J]
    (W : J→I→ℝ) (b : J→ℝ) (R A B : ℝ)
    (hR : 0≤R) (hA : ∀ j i,|W j i|≤A) (hB : ∀ j,|b j|≤B) :
    mapRadius (affine W b) R≤(Fintype.card J:ℝ)*(B+(Fintype.card I:ℝ)*A*R) ∧
    mapLip (affine W b) R≤(Fintype.card J:ℝ)*(Fintype.card I:ℝ)*A := by
  constructor
  · rw [polynomial_affine_radius]
    calc
      _≤∑ _j:J,(B+∑ _i:I,A*R) :=
        Finset.sum_le_sum (fun j _=>add_le_add (hB j)
          (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hA j i) hR)))
      _=_ := by simp [nsmul_eq_mul]; ring
  · rw [polynomial_affine_lip]
    calc
      _≤∑ _j:J,∑ _i:I,A :=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun i _=>hA j i))
      _=_ := by simp [nsmul_eq_mul]; ring

-- eps=1, gain=1 exactly as in the explicit witness.

theorem polynomial_rms_unit_radius {I : Type*} [Fintype I] [Nonempty I] (R : ℝ) :
    mapRadius (rms (fun _ : I=>1) 1 (by norm_num)) R=(Fintype.card I:ℝ)*R := by
  simp [mapRadius,rms,mul,scale,constant,coord,invFloor,Real.sqrt_one,nsmul_eq_mul]

theorem polynomial_rms_unit_lip {I : Type*} [Fintype I] [Nonempty I] (R : ℝ) :
    mapLip (rms (fun _ : I=>1) 1 (by norm_num)) R=
      (Fintype.card I:ℝ)*(1+R^2) := by
  have hc : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mapLip rms
  simp only [mul,scale,constant,coord,invFloor,rmsDen,sqrtFloor,add,squareMean,sum,
    Real.sqrt_one,one_pow,div_one,abs_one,one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add,
    Finset.sum_const,nsmul_eq_mul]
  rw [abs_of_nonneg (by positivity : 0≤1/(Fintype.card I:ℝ))]
  field_simp [hc]
  ring

theorem polynomial_compose_radius {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (G : LocalMap J K) (F : LocalMap I J) (R : ℝ) :
    mapRadius (compose G F) R=mapRadius G (mapRadius F R) := rfl

theorem polynomial_compose_lip {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (G : LocalMap J K) (F : LocalMap I J) (R : ℝ) :
    mapLip (compose G F) R=mapLip G (mapRadius F R)*mapLip F R := by
  unfold mapLip compose composeScalar
  rw [Finset.sum_mul]
  rfl

-- Exact scalar metadata of the polynomial certificate; only sums and
-- products of radii and slopes. No hidden exponential remains.

theorem polynomial_gate_product_radius {I J : Type*} [Fintype I] [Fintype J]
    (gate up : LocalMap I J) (R : ℝ) :
    mapRadius (fun j=>mul (polynomialSilu (gate j)) (up j)) R=
      ∑ j,(gate j).radius R*(up j).radius R := rfl

theorem polynomial_gate_product_lip {I J : Type*} [Fintype I] [Fintype J]
    (gate up : LocalMap I J) (R : ℝ) :
    mapLip (fun j=>mul (polynomialSilu (gate j)) (up j)) R=
      ∑ j,((gate j).radius R*(up j).lip R+
        (up j).radius R*((1+(gate j).radius R/4)*(gate j).lip R)) := rfl

variable {d : ℕ}

def polynomialIndexFF (F : IndexGatedFF d) (eps s : ℝ) :
    LocalMap (Fin (d+1)) (Fin (d+1)) :=
  polynomialSwiGLU (liftRead s (baseDen d eps) F.G F.bG)
    (liftRead s (baseDen d eps) F.U F.bU)
    (affine (fun i=>Fin.cases (fun _=>0) (fun j k=>s*F.O j k) i) (fun _=>0))

theorem polynomial_index_ff_eval (F : IndexGatedFF d) (eps s : ℝ)
    (x : V (d+1)) :
    evalMap (polynomialIndexFF F eps s) x=evalMap (physicalIndexFF F eps s) x := by
  unfold polynomialIndexFF physicalIndexFF
  exact polynomial_swiglu_eval_exact _ _ _ x

def polynomialIndexBlock {count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (he : 0<eps) : Block (d+1) :=
  {physicalIndexBlock H F eps s he with ff:=polynomialIndexFF F eps s}

theorem polynomial_index_postmap_eval {count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (he : 0<eps) (x : V (d+1)) :
    evalMap (postMap (polynomialIndexBlock H F eps s he)) x=
      evalMap (postMap (physicalIndexBlock H F eps s he)) x := by
  funext c
  unfold postMap polynomialIndexBlock physicalIndexBlock compose composeScalar
    evalMap ffResidual add coord identity
  change x c+(polynomialIndexFF F eps s c).eval
    (evalMap (rms (fun _=>1) eps he) x)=
    x c+(physicalIndexFF F eps s c).eval (evalMap (rms (fun _=>1) eps he) x)
  exact congrArg (fun z=>x c+z c)
    (polynomial_index_ff_eval F eps s (evalMap (rms (fun _=>1) eps he) x))

theorem polynomial_index_block_eval_exact {count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (he : 0<eps) (x : State (d+1)) :
    blockEval (polynomialIndexBlock H F eps s he) x=
      blockEval (physicalIndexBlock H F eps s he) x := by
  funext i
  exact polynomial_index_postmap_eval H F eps s he _

end

end LTIntRelease.LTInt.P05

