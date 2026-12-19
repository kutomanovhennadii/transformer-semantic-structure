/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernDenseHeads

namespace LTIntRelease.Literature.ModernCausal.DenseDecoder
open scoped BigOperators
open Classical LocalMaps HeadKernel DenseHeads
noncomputable section

theorem delta_self {I : Type*} [Fintype I] (x : I→ℝ) : l1Delta x x=0 := by
  simp [l1Delta]
theorem delta_add {I : Type*} [Fintype I] (x y u v : I→ℝ) :
    l1Delta (fun c=>x c+u c) (fun c=>y c+v c)≤l1Delta x y+l1Delta u v := by
  unfold l1Delta
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [show x c+u c-(y c+v c)=(x c-y c)+(u c-v c) by ring]
  exact abs_add_le _ _
theorem delta_sum {I J : Type*} [Fintype I] [Fintype J]
    (x y : J→I→ℝ) :
    l1Delta (fun c=>∑ j,x j c) (fun c=>∑ j,y j c)≤∑ j,l1Delta (x j) (y j) := by
  unfold l1Delta
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro c _
  rw [←Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

structure Block (d : ℕ) where
  count : ℕ
  heads : Fin count→Head d
  attNorm : LocalMap (Fin d) (Fin d)
  attBias : V d
  afterAtt : LocalMap (Fin d) (Fin d)
  ffNorm : LocalMap (Fin d) (Fin d)
  ff : LocalMap (Fin d) (Fin d)
  afterFF : LocalMap (Fin d) (Fin d)

-- Pre-norm: afterAtt=afterFF=identity. Post-norm: attNorm=ffNorm=identity.
-- A concrete FF is a finite affine/activation/SwiGLU network from LocalMaps.
def normalized {d : ℕ} (B : Block d) (x : State d) : State d :=
  fun i=>evalMap B.attNorm (x i)
def headSum {d : ℕ} (B : Block d) (x : State d) (i : ℕ) : V d :=
  fun c=>∑ h,headEval (B.heads h) (normalized B x) i c
def attResidual {d : ℕ} (B : Block d) (x : State d) (i : ℕ) : V d :=
  fun c=>x i c+headSum B x i c+B.attBias c
def ffResidual {d : ℕ} (B : Block d) : LocalMap (Fin d) (Fin d) :=
  fun c=>add (coord c) (composeScalar (B.ff c) B.ffNorm)
def postMap {d : ℕ} (B : Block d) : LocalMap (Fin d) (Fin d) :=
  compose B.afterFF (compose (ffResidual B) B.afterAtt)
def blockEval {d : ℕ} (B : Block d) (x : State d) : State d :=
  fun i=>evalMap (postMap B) (attResidual B x i)

def normRadius {d : ℕ} (B : Block d) (R : ℝ) := mapRadius B.attNorm R
def normLip {d : ℕ} (B : Block d) (R : ℝ) := mapLip B.attNorm R
def attRadius {d : ℕ} (B : Block d) (R : ℝ) : ℝ :=
  R+(∑ h,outputRadius (B.heads h) (normRadius B R))+∑ c,|B.attBias c|
def attLocal {d : ℕ} (B : Block d) (R : ℝ) : ℝ :=
  1+normLip B R*(∑ h,outputLocal (B.heads h) (normRadius B R))
def attMean {d : ℕ} (B : Block d) (R : ℝ) : ℝ :=
  normLip B R*(∑ h,outputMean (B.heads h) (normRadius B R))
def blockRadius {d : ℕ} (B : Block d) (R : ℝ) := mapRadius (postMap B) (attRadius B R)
def blockLocal {d : ℕ} (B : Block d) (R : ℝ) :=
  mapLip (postMap B) (attRadius B R)*attLocal B R
def blockMean {d : ℕ} (B : Block d) (R : ℝ) :=
  mapLip (postMap B) (attRadius B R)*attMean B R

theorem attRadius_nonneg {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R) :
    0≤attRadius B R := by
  unfold attRadius normRadius
  exact add_nonneg (add_nonneg hR (Finset.sum_nonneg
    (fun h _=>outputRadius_nonneg _ _ (mapRadius_nonneg _ _ hR))))
    (Finset.sum_nonneg (fun c _=>abs_nonneg _))
theorem attLocal_nonneg {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R) :
    0≤attLocal B R := by
  unfold attLocal normLip normRadius
  exact add_nonneg zero_le_one (mul_nonneg (mapLip_nonneg _ _ hR)
    (Finset.sum_nonneg (fun h _=>outputLocal_nonneg _ _ (mapRadius_nonneg _ _ hR))))
theorem attMean_nonneg {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R) :
    0≤attMean B R := by
  unfold attMean normLip normRadius
  exact mul_nonneg (mapLip_nonneg _ _ hR)
    (Finset.sum_nonneg (fun h _=>outputMean_nonneg _ _ (mapRadius_nonneg _ _ hR)))
theorem blockRadius_nonneg {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R) :
    0≤blockRadius B R := mapRadius_nonneg _ _ (attRadius_nonneg B R hR)
theorem blockLocal_nonneg {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R) :
    0≤blockLocal B R :=
  mul_nonneg (mapLip_nonneg _ _ (attRadius_nonneg B R hR)) (attLocal_nonneg B R hR)
theorem blockMean_nonneg {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R) :
    0≤blockMean B R :=
  mul_nonneg (mapLip_nonneg _ _ (attRadius_nonneg B R hR)) (attMean_nonneg B R hR)

theorem normalized_bound {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R)
    (x : State d) (hx:∀ i,Cube R (x i)) :
    ∀ i,Cube (normRadius B R) (normalized B x i) :=
  fun i=>map_bounded B.attNorm R hR _ (hx i)

theorem att_bound {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R)
    (x : State d) (hx:∀ i,Cube R (x i)) (i : ℕ) :
    Cube (attRadius B R) (attResidual B x i) := by
  intro c
  have hn := normalized_bound B R hR x hx
  have hsum : |headSum B x i c|≤∑ h,outputRadius (B.heads h) (normRadius B R) := by
    unfold headSum
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun h _=>
      head_bounded (B.heads h) _ (mapRadius_nonneg _ _ hR) _ hn i c))
  have hb : |B.attBias c|≤∑ k,|B.attBias k| :=
    Finset.single_le_sum (fun k _=>abs_nonneg (B.attBias k)) (Finset.mem_univ c)
  unfold attResidual attRadius
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hx i c) hsum)) hb)

theorem block_bound {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R)
    (x : State d) (hx:∀ i,Cube R (x i)) (i : ℕ) :
    Cube (blockRadius B R) (blockEval B x i) :=
  map_bounded _ _ (attRadius_nonneg B R hR) _ (att_bound B R hR x hx i)

theorem heads_delta {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R)
    (x y : State d) (hx:∀ i,Cube R (x i)) (hy:∀ i,Cube R (y i)) (i : ℕ) :
    l1Delta (headSum B x i) (headSum B y i)≤
      normLip B R*(∑ h,outputLocal (B.heads h) (normRadius B R))*l1Delta (x i) (y i)+
      attMean B R*Hardy.mean i (fun j=>l1Delta (x j) (y j)) := by
  let u := normalized B x
  let v := normalized B y
  let S := normRadius B R
  let P := normLip B R
  let δ : ℕ→ℝ := fun j=>l1Delta (x j) (y j)
  have hs:0≤S := mapRadius_nonneg _ _ hR
  have hp:0≤P := mapLip_nonneg _ _ hR
  have hl : ∀ j,l1Delta (u j) (v j)≤P*δ j :=
    fun j=>map_delta B.attNorm R hR _ _ (hx j) (hy j)
  have hm := Hardy.mean_mono_local i _ _ (fun j _=>hl j)
  rw [Hardy.mean_scale_local] at hm
  have hd : ∀ h : Fin B.count,l1Delta (headEval (B.heads h) u i)
      (headEval (B.heads h) v i)≤
      outputLocal (B.heads h) S*(P*δ i)+outputMean (B.heads h) S*(P*Hardy.mean i δ) := by
    intro h
    apply (head_delta (B.heads h) S hs u v (normalized_bound B R hR x hx)
      (normalized_bound B R hR y hy) i).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (hl i) (outputLocal_nonneg _ _ hs))
      (mul_le_mul_of_nonneg_left hm (outputMean_nonneg _ _ hs))
  unfold headSum
  apply (delta_sum (fun h=>headEval (B.heads h) u i) (fun h=>headEval (B.heads h) v i)).trans
  apply (Finset.sum_le_sum (fun h _=>hd h)).trans
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
  unfold attMean
  change (∑ h,outputLocal (B.heads h) S)*(P*δ i)+
    (∑ h,outputMean (B.heads h) S)*(P*Hardy.mean i δ)≤_
  dsimp [S,P,δ]
  ring_nf
  exact le_rfl

theorem att_delta {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R)
    (x y : State d) (hx:∀ i,Cube R (x i)) (hy:∀ i,Cube R (y i)) (i : ℕ) :
    l1Delta (attResidual B x i) (attResidual B y i)≤
      attLocal B R*l1Delta (x i) (y i)+attMean B R*Hardy.mean i (fun j=>l1Delta (x j) (y j)) := by
  unfold attResidual
  apply (delta_add _ _ B.attBias B.attBias).trans
  rw [delta_self,add_zero]
  apply (delta_add (x i) (y i) _ _).trans
  exact (add_le_add_left (heads_delta B R hR x y hx hy i) _).trans
    (le_of_eq (by unfold attLocal; ring))

theorem block_delta {d : ℕ} (B : Block d) (R : ℝ) (hR:0≤R)
    (x y : State d) (hx:∀ i,Cube R (x i)) (hy:∀ i,Cube R (y i)) (i : ℕ) :
    l1Delta (blockEval B x i) (blockEval B y i)≤
      blockLocal B R*l1Delta (x i) (y i)+blockMean B R*Hardy.mean i (fun j=>l1Delta (x j) (y j)) := by
  unfold blockEval blockLocal blockMean
  have hr := attRadius_nonneg B R hR
  apply (map_delta _ _ hr _ _ (att_bound B R hR x hx i) (att_bound B R hR y hy i)).trans
  exact (mul_le_mul_of_nonneg_left (att_delta B R hR x y hx hy i)
    (mapLip_nonneg _ _ hr)).trans (le_of_eq (by ring))

theorem block_prefix {d : ℕ} (B : Block d) (x y : State d) (i : ℕ)
    (h:∀ j≤ i,x j=y j) : blockEval B x i=blockEval B y i := by
  have hn : ∀ j≤ i,normalized B x j=normalized B y j := by
    intro j hj; simp [normalized,h j hj]
  have hs : headSum B x i=headSum B y i := by
    funext c
    unfold headSum
    apply Finset.sum_congr rfl
    intro j _
    rw [head_prefix _ _ _ _ hn]
  unfold blockEval attResidual
  rw [h i le_rfl,hs]

theorem block_constant {d : ℕ} (B : Block d) (x : V d) (i : ℕ) :
    blockEval B (fun _=>x) i=blockEval B (fun _=>x) 0 := by
  unfold blockEval attResidual headSum normalized
  simp_rw [head_constant]

-- Shared finite model. No dependence of parameters on input or length.
structure Model (A O : Type*) [Fintype A] [Fintype O] (d : ℕ) where
  depth : ℕ
  blocks : Fin depth→Block d
  embed : A→V d
  pos : ℕ→V d
  posBound : ℝ
  posBound_nonneg : 0≤posBound
  pos_bounded : ∀ i,Cube posBound (pos i)
  readout : LocalMap (Fin d) O

def input {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s : ℕ→A) : State d :=
  fun i c=>M.embed (s i) c+M.pos i c
def inputRadius {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) : ℝ := (∑ a,∑ c,|M.embed a c|)+M.posBound
theorem inputRadius_nonneg {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) : 0≤ inputRadius M :=
  add_nonneg (Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun c _=>abs_nonneg _)))
    M.posBound_nonneg

theorem input_bound {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s : ℕ→A) (i : ℕ) :
    Cube (inputRadius M) (input M s i) := by
  intro c
  have h1 : |M.embed (s i) c|≤∑ k,|M.embed (s i) k| :=
    Finset.single_le_sum (fun k _=>abs_nonneg (M.embed (s i) k)) (Finset.mem_univ c)
  have h2 : (∑ k,|M.embed (s i) k|)≤∑ a,∑ k,|M.embed a k| :=
    Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun k _=>abs_nonneg (M.embed a k)))
      (Finset.mem_univ (s i))
  unfold input inputRadius
  exact (abs_add_le _ _).trans (add_le_add (h1.trans h2) (M.pos_bounded i c))

def states {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s : ℕ→A) : ℕ→State d
  | 0=>input M s
  | l+1=>if h:l<M.depth then blockEval (M.blocks ⟨l,h⟩) (states M s l) else states M s l

def radius {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) : ℕ→ℝ
  | 0=>inputRadius M
  | l+1=>if h:l<M.depth then blockRadius (M.blocks ⟨l,h⟩) (radius M l) else radius M l

theorem radius_nonneg {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (l : ℕ) : 0≤radius M l := by
  induction l with
  | zero=>exact inputRadius_nonneg M
  | succ l ih=>
    unfold radius
    split
    · exact blockRadius_nonneg _ _ ih
    · exact ih

theorem states_bound {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s : ℕ→A) (l : ℕ) : ∀ i,Cube (radius M l) (states M s l i) := by
  induction l with
  | zero=>exact input_bound M s
  | succ l ih=>
    intro i
    by_cases h:l<M.depth
    · simpa [states,radius,h] using block_bound (M.blocks ⟨l,h⟩) _ (radius_nonneg M l) _ ih i
    · simpa [states,radius,h] using ih i

def distance {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (l : ℕ) (s t : ℕ→A) (i : ℕ) : ℝ :=
  l1Delta (states M s l i) (states M t l i)
def D {A O : Type*} [Fintype A] [Fintype O] {d : ℕ} (M : Model A O d) : ℝ :=
  2*(d:ℝ)*inputRadius M
def aCoeff {A O : Type*} [Fintype A] [Fintype O] {d : ℕ} (M : Model A O d) (l : ℕ) : ℝ :=
  if h:l<M.depth then blockLocal (M.blocks ⟨l,h⟩) (radius M l) else 1
def bCoeff {A O : Type*} [Fintype A] [Fintype O] {d : ℕ} (M : Model A O d) (l : ℕ) : ℝ :=
  if h:l<M.depth then blockMean (M.blocks ⟨l,h⟩) (radius M l) else 0
def logits {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) : Logits A O :=
  fun s i=>evalMap M.readout (states M s M.depth i)

theorem initial_delta {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s t : ℕ→A) (j : ℕ) (he:Edit s t j) (i : ℕ) :
    distance M 0 s t i≤D M*Hardy.spike j i := by
  by_cases h:i=j
  · have hb : ∀ c,|input M s i c-input M t i c|≤2*inputRadius M := by
      intro c
      have hh := abs_add_le (input M s i c) (-input M t i c)
      rw [abs_neg,←sub_eq_add_neg] at hh
      linarith [input_bound M s i c,input_bound M t i c]
    unfold distance
    change l1Delta (input M s i) (input M t i)≤_
    unfold l1Delta D
    calc
      _ ≤ ∑ _ : Fin d,2*inputRadius M := Finset.sum_le_sum (fun c _=>hb c)
      _ = _ := by simp [Hardy.spike,h]; ring
  · have hsame : input M s i=input M t i := by
      funext c; simp [input,he i h]
    simp [distance,states,hsame,delta_self,Hardy.spike,h]

theorem step_delta {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s t : ℕ→A) (l : ℕ) (hl:l<M.depth) (i : ℕ) :
    distance M (l+1) s t i≤aCoeff M l*distance M l s t i+
      bCoeff M l*Hardy.mean i (distance M l s t) := by
  simpa [distance,states,aCoeff,bCoeff,hl] using block_delta (M.blocks ⟨l,hl⟩)
    (radius M l) (radius_nonneg M l) (states M s l) (states M t l)
    (states_bound M s l) (states_bound M t l) i

def certificate {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) : RecurrenceCertificate (logits M) where
  depth := M.depth
  D := D M
  headLip := mapLip M.readout (radius M M.depth)
  a := aCoeff M
  b := bCoeff M
  distance := distance M
  D_nonneg := by unfold D; exact mul_nonneg (by positivity) (inputRadius_nonneg M)
  headLip_nonneg := mapLip_nonneg _ _ (radius_nonneg M _)
  a_nonneg := by
    intro l; unfold aCoeff; split
    · exact blockLocal_nonneg _ _ (radius_nonneg M l)
    · exact zero_le_one
  b_nonneg := by
    intro l; unfold bCoeff; split
    · exact blockMean_nonneg _ _ (radius_nonneg M l)
    · exact le_rfl
  distance_nonneg := fun l s t i=>l1Delta_nonneg _ _
  initial := initial_delta M
  step := step_delta M
  readout := by
    intro s t i c
    exact (coord_le_delta _ _ c).trans
      (map_delta _ _ (radius_nonneg M _) _ _
        (states_bound M s M.depth i) (states_bound M t M.depth i))

theorem states_prefix {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s t : ℕ→A) (l i : ℕ) (h:∀ j≤ i,s j=t j) :
    states M s l i=states M t l i := by
  induction l generalizing i with
  | zero=>funext c; simp [states,input,h i le_rfl]
  | succ l ih=>
    by_cases hl:l<M.depth
    · simp only [states, dif_pos hl]
      apply block_prefix
      intro j hj
      exact ih j (fun k hk=>h k (hk.trans hj))
    · simpa [states,hl] using ih i h

theorem model_prefix_causal {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) : PrefixCausal (logits M) := by
  intro s t i h c
  unfold logits
  rw [states_prefix M s t M.depth i h]

-- Pure RoPE: positions may affect Q/K scores; the additive position channel
-- is zero. All local maps and V are independent of position.
theorem constant_states {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (hpos:∀ i,M.pos i=fun _=>0)
    (a : A) (l : ℕ) : ∀ i,states M (fun _=>a) l i=states M (fun _=>a) l 0 := by
  induction l with
  | zero=>intro i; funext c; simp [states,input,hpos i,hpos 0]
  | succ l ih=>
    intro i
    by_cases hl:l<M.depth
    · have he : states M (fun _=>a) l=fun _=>states M (fun _=>a) l 0 := funext ih
      simp only [states,dif_pos hl]
      rw [he]
      exact block_constant _ _ _
    · simpa [states,hl] using ih i

theorem model_homogeneous {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (hpos:∀ i,M.pos i=fun _=>0) : Homogeneous (logits M) := by
  intro a i c
  unfold logits
  rw [constant_states M hpos a M.depth i]

theorem model_sharp {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s t : ℕ→A) (j i : ℕ) (he:Edit s t j) (hi:j< i) (a : O) :
    |logits M s i a-logits M t i a|≤
      sensitivityBudget (certificate M)*Hardy.envelope (M.depth-1) i :=
  certificate_sharp (certificate M) s t j i he hi a

theorem model_bos_necessary {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model (Option A) O d) (hpos:∀ i,M.pos i=fun _=>0)
    (f : List A→O) (γ : ℝ) (hγ:0<γ)
    (hf:RobustLaw (bosLogits (logits M)) f γ) :
    ∃ k : ℕ,∃ g : A→O,∀ i≥k,∀ s : ℕ→A,f («prefix» s i)=g (s i) :=
  bos_homogeneous_necessary (logits M) (certificate_vanishing (certificate M))
    (model_homogeneous M hpos) f γ hγ hf

end
end LTIntRelease.Literature.ModernCausal.DenseDecoder
