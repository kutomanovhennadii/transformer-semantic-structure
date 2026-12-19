/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernReferenceBlocks

namespace LTIntRelease.Literature.ModernCausal.ProgramSimulation
open scoped BigOperators
open Classical LocalMaps DenseHeads DenseDecoder AnchorSimulation ReferenceBlocks
noncomputable section

def Close {d : ℕ} (u v : State d) (e : ℝ) : Prop :=
  ∀ i j,|u i j-v i j|≤e

def rowSlope {d : ℕ} (w : Fin d→ℝ) : ℝ := ∑ j,|w j|
theorem rowSlope_nonneg {d : ℕ} (w : Fin d→ℝ) : 0≤rowSlope w :=
  Finset.sum_nonneg (fun j _=>abs_nonneg _)
theorem affineRadius_nonneg {d : ℕ} (w : Fin d→ℝ) (b R : ℝ) (hR:0≤R) :
    0≤affineRadius w b R :=
  add_nonneg (abs_nonneg _) (mul_nonneg (rowSlope_nonneg w) hR)
theorem affine_close {d : ℕ} (w : Fin d→ℝ) (b : ℝ) (u v : V d) (e : ℝ)
    (h:∀ j,|u j-v j|≤e) :
    |affineValue w b u-affineValue w b v|≤rowSlope w*e := by
  unfold affineValue rowSlope
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

def rowRadius {d : ℕ} (op : Op d) (R : ℝ) (j : Fin d) : ℝ :=
  match op with
  | .mean F=>affineRadius (F.W j) (F.bias j) R
  | .ff F=>∑ h,|F.out j h| *affineRadius (F.W h) (F.bias h) R

def opSlope {d : ℕ} (op : Op d) (j : Fin d) : ℝ :=
  match op with
  | .mean F=>rowSlope (F.W j)
  | .ff F=>∑ h,|F.out j h| *rowSlope (F.W h)

theorem rowRadius_nonneg {d : ℕ} (op : Op d) (R : ℝ) (hR:0≤R) (j : Fin d) :
    0≤rowRadius op R j := by
  cases op with
  | mean F=>exact affineRadius_nonneg _ _ _ hR
  | ff F=>exact Finset.sum_nonneg (fun h _=>mul_nonneg (abs_nonneg _)
      (affineRadius_nonneg _ _ _ hR))
theorem opSlope_nonneg {d : ℕ} (op : Op d) (j : Fin d) : 0≤opSlope op j := by
  cases op with
  | mean F=>exact rowSlope_nonneg _
  | ff F=>exact Finset.sum_nonneg (fun h _=>mul_nonneg (abs_nonneg _) (rowSlope_nonneg _))

def stepRadius {d : ℕ} (op : Op d) (R : ℝ) : ℝ := R+∑ j,rowRadius op R j
def stepLip {d : ℕ} (op : Op d) : ℝ := 1+∑ j,opSlope op j
def stepCost {d : ℕ} (op : Op d) (ε R : ℝ) : ℝ := ∑ j,opError op ε 1 1 R j

theorem stepRadius_nonneg {d : ℕ} (op : Op d) (R : ℝ) (hR:0≤R) :
    0≤stepRadius op R := add_nonneg hR (Finset.sum_nonneg (fun j _=>rowRadius_nonneg op R hR j))
theorem stepLip_nonneg {d : ℕ} (op : Op d) : 0≤stepLip op :=
  add_nonneg zero_le_one (Finset.sum_nonneg (fun j _=>opSlope_nonneg op j))
theorem opError_nonneg {d : ℕ} (op : Op d) (ε s k R : ℝ) (hk:0<k) (hR:0≤R)
    (j : Fin d) : 0≤opError op ε s k R j := by
  cases op with
  | mean F=>exact mul_nonneg (rhoError_nonneg _ _ _ _) (affineRadius_nonneg _ _ _ hR)
  | ff F=>
    unfold opError ffError
    apply Finset.sum_nonneg
    intro h _
    exact mul_nonneg (abs_nonneg _) (add_nonneg (div_nonneg zero_le_one hk.le)
      (mul_nonneg (mul_nonneg (by norm_num) (rhoError_nonneg _ _ _ _))
        (affineRadius_nonneg _ _ _ hR)))
theorem stepCost_nonneg {d : ℕ} (op : Op d) (ε R : ℝ) (hR:0≤R) : 0≤stepCost op ε R :=
  Finset.sum_nonneg (fun j _=>opError_nonneg op ε 1 1 R zero_lt_one hR j)

theorem ideal_step_bound {d : ℕ} (op : Op d) (u : State d) (R : ℝ) (hR:0≤R)
    (hu:∀ i,Cube R (u i)) (i : ℕ) :
    Cube (stepRadius op R) (idealStep op u i) := by
  intro j
  have hsum : rowRadius op R j≤∑ c,rowRadius op R c :=
    Finset.single_le_sum (fun c _=>rowRadius_nonneg op R hR c) (Finset.mem_univ j)
  have h : |idealStep op u i j-u i j|≤rowRadius op R j := by
    cases op with
    | mean F=>
      simp only [idealStep,add_sub_cancel_left,rowRadius,idealMean]
      apply mean_abs_bound
      · exact affineRadius_nonneg _ _ _ hR
      · intro t _; exact affineValue_bound _ _ R _ hR (hu t)
    | ff F=>
      simp only [idealStep,add_sub_cancel_left,rowRadius,idealFF]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro h _
      rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤BOSCode.relu (affineValue (F.W h) (F.bias h) (u i))
        from le_max_left 0 _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (max_le (abs_nonneg _) (le_abs_self _)).trans
        (affineValue_bound _ _ R _ hR (hu i))
  have he : |idealStep op u i j|≤|u i j|+|idealStep op u i j-u i j| := by
    simpa using abs_add_le (u i j) (idealStep op u i j-u i j)
  unfold stepRadius
  exact he.trans (add_le_add (hu i j) (h.trans hsum))

theorem ideal_step_close {d : ℕ} (op : Op d) (u v : State d) (e : ℝ) (he:0≤e)
    (h:Close u v e) : Close (idealStep op u) (idealStep op v) (stepLip op*e) := by
  intro i j
  have hsum : opSlope op j≤∑ c,opSlope op c :=
    Finset.single_le_sum (fun c _=>opSlope_nonneg op c) (Finset.mem_univ j)
  have h0 : |(idealStep op u i j-u i j)-(idealStep op v i j-v i j)|≤opSlope op j*e := by
    cases op with
    | mean F=>
      simp only [idealStep,add_sub_cancel_left,idealMean,opSlope]
      have heq : Hardy.mean i (fun t=>affineValue (F.W j) (F.bias j) (u t))-
          Hardy.mean i (fun t=>affineValue (F.W j) (F.bias j) (v t))=
          Hardy.mean i (fun t=>affineValue (F.W j) (F.bias j) (u t)-
            affineValue (F.W j) (F.bias j) (v t)) := by
        unfold Hardy.mean
        rw [←sub_div,←Finset.sum_sub_distrib]
      rw [heq]
      exact mean_abs_bound _ _ _ (mul_nonneg (rowSlope_nonneg _) he)
        (fun t _=>affine_close _ _ _ _ e (h t))
    | ff F=>
      simp only [idealStep,add_sub_cancel_left,idealFF,opSlope]
      rw [←Finset.sum_sub_distrib,Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [←mul_sub,abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((max_fixed_delta 0 _ _).trans (affine_close _ _ _ _ e (h i))) (abs_nonneg _)
  have hh : |idealStep op u i j-idealStep op v i j|≤
      |u i j-v i j|+|(idealStep op u i j-u i j)-(idealStep op v i j-v i j)| := by
    rw [show idealStep op u i j-idealStep op v i j=(u i j-v i j)+
      ((idealStep op u i j-u i j)-(idealStep op v i j-v i j)) by ring]
    exact abs_add_le _ _
  apply hh.trans
  apply (add_le_add (h i j) (h0.trans (mul_le_mul_of_nonneg_right hsum he))).trans
  unfold stepLip
  exact le_of_eq (by ring)

theorem rhoError_scale (d : ℕ) (ε s R : ℝ) :
    rhoError d ε s R=s^2*rhoError d ε 1 R := by
  unfold rhoError
  ring

theorem op_error_scale {d : ℕ} (op : Op d) (ε R : ℝ) (hR:0≤R) (m : ℕ)
    (j : Fin d) :
    opError op ε (BOSCode.q m) (Hardy.N m) R j≤
      BOSCode.q m*opError op ε 1 1 R j := by
  have hq := BOSCode.q_pos m
  have hq1 := BOSCode.q_le_one m
  have hq2 : BOSCode.q m^2≤BOSCode.q m := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1)]
  cases op with
  | mean F=>
    unfold opError
    dsimp only
    rw [rhoError_scale d ε (BOSCode.q m) R]
    have hh := mul_le_mul_of_nonneg_right hq2
      (mul_nonneg (rhoError_nonneg d ε 1 R) (affineRadius_nonneg (F.W j) (F.bias j) R hR))
    nlinarith only [hh]
  | ff F=>
    unfold opError ffError
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    rw [rhoError_scale d ε (BOSCode.q m) R]
    have he : 1/Hardy.N m=BOSCode.q m := rfl
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hq2
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (rhoError_nonneg d ε 1 R))
        (affineRadius_nonneg (F.W h) (F.bias h) R hR))
    have ht : BOSCode.q m+2*(BOSCode.q m^2*rhoError d ε 1 R)*
        affineRadius (F.W h) (F.bias h) R≤
        BOSCode.q m*(1/1+2*rhoError d ε 1 R*affineRadius (F.W h) (F.bias h) R) := by
      nlinarith only [hh]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (le_of_eq (by ring))

theorem actual_ideal_error {d : ℕ} (op : Op d) (ε R : ℝ) (he:0<ε) (hR:0≤R)
    (m : ℕ) (u : State d) (hu:∀ i,Cube R (u i)) :
    Close (actualStep op ε (BOSCode.q m) (Hardy.N m) u) (idealStep op u)
      (stepCost op ε R*BOSCode.q m) := by
  intro i j
  have hsum : opError op ε 1 1 R j≤stepCost op ε R :=
    Finset.single_le_sum (fun c _=>opError_nonneg op ε 1 1 R zero_lt_one hR c) (Finset.mem_univ j)
  apply (op_error op ε (BOSCode.q m) (Hardy.N m) R he (Hardy.N_pos m) hR u hu i j).trans
  exact (op_error_scale op ε R hR m j).trans
    ((mul_le_mul_of_nonneg_left hsum (BOSCode.q_pos m).le).trans (le_of_eq (mul_comm _ _)))

theorem actual_step_bound {d : ℕ} (op : Op d) (ε R : ℝ) (he:0<ε) (hR:0≤R)
    (m : ℕ) (u : State d) (hu:∀ i,Cube R (u i)) (i : ℕ) :
    Cube (stepRadius op R+stepCost op ε R) (actualStep op ε (BOSCode.q m) (Hardy.N m) u i) := by
  intro j
  have h1 := actual_ideal_error op ε R he hR m u hu i j
  have h2 := ideal_step_bound op u R hR hu i j
  have h3 : stepCost op ε R*BOSCode.q m≤stepCost op ε R := by
    simpa using mul_le_mul_of_nonneg_left (BOSCode.q_le_one m) (stepCost_nonneg op ε R hR)
  have h4 : |actualStep op ε (BOSCode.q m) (Hardy.N m) u i j|≤
      |idealStep op u i j|+|actualStep op ε (BOSCode.q m) (Hardy.N m) u i j-idealStep op u i j| := by
    simpa using abs_add_le (idealStep op u i j)
      (actualStep op ε (BOSCode.q m) (Hardy.N m) u i j-idealStep op u i j)
  exact h4.trans (add_le_add h2 (h1.trans h3))

structure Program (d : ℕ) where
  depth : ℕ
  op : Fin depth→Op d

def idealStates {d : ℕ} (P : Program d) (u : State d) : ℕ→State d
  | 0=>u
  | l+1=>if h:l<P.depth then idealStep (P.op ⟨l,h⟩) (idealStates P u l) else idealStates P u l
def actualStates {d : ℕ} (P : Program d) (ε : ℝ) (m : ℕ) (u : State d) : ℕ→State d
  | 0=>u
  | l+1=>if h:l<P.depth then actualStep (P.op ⟨l,h⟩) ε (BOSCode.q m) (Hardy.N m)
      (actualStates P ε m u l) else actualStates P ε m u l

def programRadius {d : ℕ} (P : Program d) (ε R : ℝ) : ℕ→ℝ
  | 0=>R
  | l+1=>if h:l<P.depth then
      stepRadius (P.op ⟨l,h⟩) (programRadius P ε R l)+
        stepCost (P.op ⟨l,h⟩) ε (programRadius P ε R l)
    else programRadius P ε R l
def programCost {d : ℕ} (P : Program d) (ε R : ℝ) : ℕ→ℝ
  | 0=>0
  | l+1=>if h:l<P.depth then stepLip (P.op ⟨l,h⟩)*programCost P ε R l+
      stepCost (P.op ⟨l,h⟩) ε (programRadius P ε R l)
    else programCost P ε R l

-- Same constants for all lengths and all initial streams in the given cube.
theorem program_bounds {d : ℕ} (P : Program d) (ε R : ℝ) (he:0<ε) (hR:0≤R)
    (m : ℕ) (u : State d) (hu:∀ i,Cube R (u i)) (l : ℕ) :
    0≤programRadius P ε R l ∧ 0≤programCost P ε R l ∧
    (∀ i,Cube (programRadius P ε R l) (idealStates P u l i)) ∧
    (∀ i,Cube (programRadius P ε R l) (actualStates P ε m u l i)) ∧
    Close (actualStates P ε m u l) (idealStates P u l)
      (programCost P ε R l*BOSCode.q m) := by
  induction l with
  | zero=>exact ⟨hR,le_rfl,hu,hu,by intro i j; simp [actualStates,idealStates,programCost]⟩
  | succ l ih=>
    obtain ⟨hr,hc,hi,ha,hd⟩ := ih
    by_cases hl:l<P.depth
    · let op:=P.op ⟨l,hl⟩
      let R':=programRadius P ε R l
      let C:=programCost P ε R l
      have hcost := stepCost_nonneg op ε R' hr
      have hlocal := actual_ideal_error op ε R' he hr m (actualStates P ε m u l) ha
      have hlip := ideal_step_close op _ _ (C*BOSCode.q m)
        (mul_nonneg hc (BOSCode.q_pos m).le) hd
      simp only [programRadius,programCost,idealStates,actualStates,dif_pos hl]
      refine ⟨add_nonneg (stepRadius_nonneg op R' hr) hcost,
        add_nonneg (mul_nonneg (stepLip_nonneg op) hc) hcost,?_,?_,?_⟩
      · intro i j
        exact (ideal_step_bound op _ R' hr hi i j).trans (le_add_of_nonneg_right hcost)
      · intro i
        exact actual_step_bound op ε R' he hr m _ ha i
      · intro i j
        apply (abs_sub_triangle _ (idealStep op (actualStates P ε m u l) i j) _).trans
        exact (add_le_add (hlocal i j) (hlip i j)).trans (le_of_eq (by ring))
    · simpa [programRadius,programCost,idealStates,actualStates,hl] using
        (show 0≤programRadius P ε R l ∧ 0≤programCost P ε R l ∧
          (∀ i,Cube (programRadius P ε R l) (idealStates P u l i)) ∧
          (∀ i,Cube (programRadius P ε R l) (actualStates P ε m u l i)) ∧
          Close (actualStates P ε m u l) (idealStates P u l) (programCost P ε R l*BOSCode.q m)
          from ⟨hr,hc,hi,ha,hd⟩)

def compileModel {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (P : Program d) (emb : A→V d) (r : O→Fin d)
    (ε : ℝ) (he:0<ε) (m : ℕ) : Model A O (d+1) where
  depth := P.depth
  blocks := fun l=>compileOp (P.op l) ε (BOSCode.q m) (Hardy.N m) he
  embed := fun a=>pack (BOSCode.q m) (emb a)
  pos := fun _ _=>0
  posBound := 0
  posBound_nonneg := le_rfl
  pos_bounded := by intros; intro j; simp
  readout := finalReadout r ε (BOSCode.q m) he

theorem compile_states {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (P : Program d) (emb : A→V d) (r : O→Fin d) (ε : ℝ) (he:0<ε)
    (m : ℕ) (s : ℕ→A) (l : ℕ) :
    states (compileModel P emb r ε he m) s l=
      fun i=>pack (BOSCode.q m) (actualStates P ε m (fun i=>emb (s i)) l i) := by
  induction l with
  | zero=>
    funext i j
    simp [states,input,compileModel,actualStates]
  | succ l ih=>
    by_cases hl:l<P.depth
    · have hd : l<(compileModel P emb r ε he m).depth := hl
      rw [states,dif_pos hd,ih]
      simp only [actualStates,dif_pos hl]
      exact compileOp_exact (P.op ⟨l,hl⟩) ε (BOSCode.q m) (Hardy.N m) he
        (BOSCode.q_pos m) (Hardy.N_pos m) _
    · simpa [states,compileModel,actualStates,hl] using ih

theorem compile_logits {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (P : Program d) (emb : A→V d) (r : O→Fin d) (ε : ℝ) (he:0<ε)
    (m : ℕ) (s : ℕ→A) (i : ℕ) (a : O) :
    logits (compileModel P emb r ε he m) s i a=
      actualStates P ε m (fun i=>emb (s i)) P.depth i (r a)/
        den ε (BOSCode.q m) (actualStates P ε m (fun i=>emb (s i)) P.depth i) := by
  unfold logits
  rw [show (compileModel P emb r ε he m).depth=P.depth from rfl,compile_states]
  exact finalReadout_eval r ε (BOSCode.q m) he (BOSCode.q_pos m) _ a

theorem den_upper {d : ℕ} (ε s R : ℝ) (he:0<ε) (hR:0≤R) (u : V d) (hu:Cube R u) :
    den ε s u≤Real.sqrt ((1+s^2*(d:ℝ)*R^2)/((d:ℝ)+1)+ε) := by
  unfold den
  apply Real.sqrt_le_sqrt
  have hs : (∑ j,u j^2)≤(d:ℝ)*R^2 := by
    calc
      _ ≤ ∑ _ : Fin d,R^2 := by
        apply Finset.sum_le_sum
        intro j _
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
      _ = _ := by simp
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [hh]

-- Uniform margin preservation for any finite program, on any domain D of
-- histories. This supplies a concrete target-model witness, not a new axiom.
theorem compile_margin {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (P : Program d) (emb : A→V d) (r : O→Fin d) (ε R γ : ℝ)
    (he:0<ε) (hR:0≤R) (hγ:0<γ) (hemb:∀ a,Cube R (emb a))
    (valid : (ℕ→A)→ℕ→Prop) (target : (ℕ→A)→ℕ→O)
    (h : ∀ s i,valid s i→∀ b,b≠target s i→γ≤
      idealStates P (fun t=>emb (s t)) P.depth i (r (target s i))-
        idealStates P (fun t=>emb (s t)) P.depth i (r b)) :
    ∃ m : ℕ,∃ δ : ℝ,0<δ ∧∀ s i,valid s i→
      Margin (logits (compileModel P emb r ε he m) s i) (target s i) δ := by
  let C:=programCost P ε R P.depth
  let R':=programRadius P ε R P.depth
  obtain ⟨m,hm⟩ := exists_nat_gt (4*C/γ)
  have hq : C*BOSCode.q m<γ/4 := by
    unfold BOSCode.q
    have hN:4*C/γ<Hardy.N m := by unfold Hardy.N; linarith
    have h1 := (div_lt_iff₀ hγ).1 hN
    rw [mul_one_div]
    apply (div_lt_iff₀ (Hardy.N_pos m)).2
    linarith
  let B:=Real.sqrt ((1+(BOSCode.q m)^2*(d:ℝ)*R'^2)/((d:ℝ)+1)+ε)
  have hB:0<B := by dsimp [B]; positivity
  refine ⟨m,γ/(2*B),by positivity,?_⟩
  intro s i hv b hb
  have hs := program_bounds P ε R he hR m (fun t=>emb (s t)) (fun t=>hemb (s t)) P.depth
  let u:=actualStates P ε m (fun t=>emb (s t)) P.depth i
  have h1 := abs_le.mp (hs.2.2.2.2 i (r (target s i)))
  have h2 := abs_le.mp (hs.2.2.2.2 i (r b))
  have hgap : γ/2≤u (r (target s i))-u (r b) := by
    dsimp [u,C] at *
    linarith [h s i hv b hb]
  have hd := den_upper ε (BOSCode.q m) R' he hs.1 u (hs.2.2.2.1 i)
  have hden := den_pos ε (BOSCode.q m) he u
  rw [compile_logits,compile_logits,←sub_div]
  have hlow : (γ/2)/B≤(γ/2)/den ε (BOSCode.q m) u :=
    div_le_div_of_nonneg_left (by positivity) hden hd
  exact (le_of_eq (by ring : γ/(2*B)=(γ/2)/B)).trans
    (hlow.trans (div_le_div_of_nonneg_right hgap hden.le))

end
end LTIntRelease.Literature.ModernCausal.ProgramSimulation
