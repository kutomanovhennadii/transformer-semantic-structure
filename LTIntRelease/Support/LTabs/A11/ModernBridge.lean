/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Theorem 97. -/
import LTIntRelease.Support.LTabs.A11.Numeric
import LTIntRelease.Support.LTabs.A11.Transport
import LTIntRelease.Support.Literature.ModernProgramSimulation

/- Separate concrete witness for the local component contracts.
   The abstract theorem does not import this module. -/
namespace LTIntRelease.LTabs.A11
noncomputable section
namespace Modern
open LTIntRelease.Literature.ModernCausal
open AnchorSimulation ReferenceBlocks ProgramSimulation LocalMaps DenseHeads

/- Paper: Theorem 97 "Realization bridge" (Section 1.6). -/
def modernStack {d : ℕ} {A O : Type*} (P : A11.Program d)
    (emb : A → Work d) (r : O → Fin d)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) : Stack P A O where
  physicalWidth := d+1
  encode := pack (BOSCode.q m)
  decode := unpack (BOSCode.q m)
  leftInverse := unpack_pack _ (BOSCode.q_pos m)
  embed := fun a => pack (BOSCode.q m) (emb a)
  block := fun l => DenseDecoder.blockEval
    (compileOp (Transport.toOp (P.op l)) ε (BOSCode.q m) (Hardy.N m) he)
  block_prefix := fun l x y i h => DenseDecoder.block_prefix _ x y i h
  -- Multiplication by baseDen is an ordinary positive scaling of the
  -- independent affine output; this is the normalized score convention.
  readout := fun x b => baseDen d ε * evalMap (finalReadout r ε (BOSCode.q m) he) x b

theorem local_contract {d : ℕ} {A O : Type*} (P : A11.Program d)
    (emb : A → Work d) (r : O → Fin d) (ε R δ : ℝ)
    (he : 0 < ε) (hR : 0 ≤ R) (m : ℕ)
    (hδ : ∀ l : Fin P.depth, stepCost (Transport.toOp (P.op l)) ε R *
      BOSCode.q m ≤ δ) :
    LocalContract (modernStack P emb r ε he m) emb R δ := by
  refine ⟨fun a => rfl,?_⟩
  intro l u hu
  let op := Transport.toOp (P.op l)
  let v := actualStep op ε (BOSCode.q m) (Hardy.N m) u
  refine ⟨v,?_,?_⟩
  · exact compileOp_exact op ε (BOSCode.q m) (Hardy.N m) he
      (BOSCode.q_pos m) (Hardy.N_pos m) u
  · rw [Transport.step_eq]
    exact close_mono (actual_ideal_error op ε R he hR m u hu) (hδ l)

def denBound (d : ℕ) (ε s R : ℝ) : ℝ :=
  Real.sqrt ((1+s^2*(d:ℝ)*R^2)/((d:ℝ)+1)+ε)

theorem denBound_pos (d : ℕ) (ε s R : ℝ) (he : 0 < ε) :
    0 < denBound d ε s R := by
  unfold denBound
  positivity

theorem normalized_readout {d : ℕ} {A O : Type*} (P : A11.Program d)
    (emb : A → Work d) (r : O → Fin d) (ε : ℝ) (he : 0 < ε)
    (m : ℕ) (u : Work d) (b : O) :
    (modernStack P emb r ε he m).readout
      ((modernStack P emb r ε he m).encode u) b =
      rho ε (BOSCode.q m) u * u (r b) := by
  change baseDen d ε * evalMap (finalReadout r ε (BOSCode.q m) he)
    (pack (BOSCode.q m) u) b = _
  rw [finalReadout_eval r ε _ he (BOSCode.q_pos m)]
  unfold rho
  ring

theorem score_contract {d : ℕ} {A O : Type*} (P : A11.Program d)
    (emb : A → Work d) (r : O → Fin d) (ε R : ℝ)
    (he : 0 < ε) (hR : 0 ≤ R) (m : ℕ) :
    ScoreContract (modernStack P emb r ε he m) r R
      (baseDen d ε / denBound d ε (BOSCode.q m) R) 0 := by
  intro u hu
  refine ⟨0,rho ε (BOSCode.q m) u,?_,?_⟩
  · unfold rho denBound
    exact div_le_div_of_nonneg_left (baseDen_pos d ε he).le
      (den_pos ε _ he u) (den_upper ε _ R he hR u hu)
  · intro b
    rw [normalized_readout]
    simp

theorem numeric_readout_error {d : ℕ} {A O : Type*} (P : A11.Program d)
    (emb : A → Work d) (r : O → Fin d) (ε R : ℝ)
    (he : 0 < ε) (hR : 0 ≤ R) (m : ℕ)
    (u : Work d) (hu : ∀ j, |u j| ≤ R) (b : O) :
    |(modernStack P emb r ε he m).readout
      ((modernStack P emb r ε he m).encode u) b-u (r b)| ≤
      rhoError d ε (BOSCode.q m) R * R := by
  rw [normalized_readout,show rho ε (BOSCode.q m) u*u (r b)-u (r b)=
    (rho ε (BOSCode.q m) u-1)*u (r b) by ring,abs_mul]
  have hr := rho_range ε (BOSCode.q m) he u
  rw [abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub]
  exact mul_le_mul (rho_error ε _ R he hR u hu) (hu (r b))
    (abs_nonneg _) (rhoError_nonneg _ _ _ _)

def totalLocalCost {d : ℕ} (P : A11.Program d) (ε R : ℝ) : ℝ :=
  ∑ l : Fin P.depth, stepCost (Transport.toOp (P.op l)) ε R

theorem choose_scale {d : ℕ} (P : A11.Program d) (ε R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ l : Fin P.depth,
      stepCost (Transport.toOp (P.op l)) ε R * BOSCode.q m ≤ δ := by
  let C := totalLocalCost P ε R
  have hC : 0 ≤ C := Finset.sum_nonneg (fun l _ => stepCost_nonneg _ _ _ hR)
  obtain ⟨m,hm⟩ := exists_nat_gt (C/δ)
  have hm' : C/δ < Hardy.N m := by unfold Hardy.N; linarith
  have hC' : C < δ * Hardy.N m := by
    have := (div_lt_iff₀ hδ).mp hm'
    linarith
  refine ⟨m,?_⟩
  intro l
  have hl : stepCost (Transport.toOp (P.op l)) ε R ≤ C :=
    Finset.single_le_sum (fun j _ => stepCost_nonneg (Transport.toOp (P.op j)) ε R hR)
      (Finset.mem_univ l)
  unfold BOSCode.q
  rw [mul_one_div]
  apply (div_le_iff₀ (Hardy.N_pos m)).2
  exact hl.trans hC'.le

-- Fixed epsilon; m is chosen once from the finite program and cube,
-- never from the input length or word.
/- Paper: Theorem 97 "Realization bridge" (Section 1.6). -/
theorem modern_contract_witness {d : ℕ} {A O : Type*} (P : A11.Program d)
    (emb : A → Work d) (r : O → Fin d) (ε R δ : ℝ)
    (he : 0 < ε) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ lam : ℝ, 0 < lam ∧
      LocalContract (modernStack P emb r ε he m) emb R δ ∧
      ScoreContract (modernStack P emb r ε he m) r R lam 0 := by
  obtain ⟨m,hm⟩ := choose_scale P ε R δ hR hδ
  refine ⟨m,baseDen d ε / denBound d ε (BOSCode.q m) R,
    div_pos (baseDen_pos d ε he) (denBound_pos _ _ _ _ he),?_ ,?_⟩
  · exact local_contract P emb r ε R δ he hR m hm
  · exact score_contract P emb r ε R he hR m

def modernMember {A O : Type*} (ε : ℝ) (he : 0 < ε)
    {d : ℕ} {P : A11.Program d} (M : Stack P A O) : Prop :=
  ∃ (emb : A → Work d) (r : O → Fin d) (m : ℕ),
    M = modernStack P emb r ε he m

theorem modern_class_contract (A O : Type*) (ε : ℝ) (he : 0 < ε) :
    ClassContract A O (modernMember ε he) := by
  intro d P emb r R δ hR hδ
  obtain ⟨m,lam,hlam,hLocal,hScore⟩ :=
    modern_contract_witness P emb r ε R δ he hR hδ
  exact ⟨modernStack P emb r ε he m,lam,0,⟨emb,r,m,rfl⟩,
    hlam,le_rfl,by linarith,hLocal,hScore⟩

-- Concrete syntax, with the positive scale folded into the final map.
def modernModel {d : ℕ} {A O : Type*} [Fintype A] [Fintype O]
    (P : A11.Program d) (emb : A → Work d) (r : O → Fin d)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) : DenseDecoder.Model A O (d+1) :=
  let M := compileModel (Transport.toProgram P) emb r ε he m
  {M with readout := fun a => scale (baseDen d ε) (M.readout a)}

theorem physical_run_model {d : ℕ} {A O : Type*} [Fintype A] [Fintype O]
    (P : A11.Program d) (emb : A → Work d) (r : O → Fin d)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) (s : ℕ → A) (l : ℕ) :
    physicalRun (modernStack P emb r ε he m) s l =
      DenseDecoder.states (modernModel P emb r ε he m) s l := by
  induction l with
  | zero =>
    funext i j
    simp [physicalRun,DenseDecoder.states,DenseDecoder.input,modernStack,
      modernModel,compileModel]
  | succ l ih =>
    by_cases hl : l < P.depth
    · have hd : l < (modernModel P emb r ε he m).depth := hl
      rw [physicalRun,dif_pos hl,ih,DenseDecoder.states,dif_pos hd]
      rfl
    · have hd : ¬l < (modernModel P emb r ε he m).depth := hl
      rw [physicalRun,dif_neg hl,DenseDecoder.states,dif_neg hd]
      exact ih

theorem logits_model {d : ℕ} {A O : Type*} [Fintype A] [Fintype O]
    (P : A11.Program d) (emb : A → Work d) (r : O → Fin d)
    (ε : ℝ) (he : 0 < ε) (m : ℕ) (s : ℕ → A) (i : ℕ) :
    A11.logits (modernStack P emb r ε he m) s i =
      DenseDecoder.logits (modernModel P emb r ε he m) s i := by
  funext b
  unfold A11.logits DenseDecoder.logits
  rw [physical_run_model]
  rfl

-- The same scale must meet BOTH requirements. Choosing two scales for
-- separate witnesses would not prove the numerical component contract.
theorem choose_joint_scale {d : ℕ} (P : A11.Program d) (ε R δ e : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) (he : 0 < e) :
    ∃ m : ℕ, (∀ l : Fin P.depth,
      stepCost (Transport.toOp (P.op l)) ε R * BOSCode.q m ≤ δ) ∧
      rhoError d ε (BOSCode.q m) R * R ≤ e := by
  let C := totalLocalCost P ε R
  let B := rhoError d ε 1 R * R
  have hC : 0 ≤ C := Finset.sum_nonneg (fun l _ => stepCost_nonneg _ _ _ hR)
  have hB : 0 ≤ B := mul_nonneg (rhoError_nonneg _ _ _ _) hR
  obtain ⟨m,hm⟩ := exists_nat_gt (C/δ+B/e)
  have hN : C/δ+B/e < Hardy.N m := by
    unfold Hardy.N
    linarith
  have hC' : C < δ*Hardy.N m := by
    have hh : C/δ < Hardy.N m := by
      linarith [div_nonneg hB he.le]
    have hh' := (div_lt_iff₀ hδ).mp hh
    linarith
  have hB' : B < e*Hardy.N m := by
    have hh : B/e < Hardy.N m := by
      linarith [div_nonneg hC hδ.le]
    have hh' := (div_lt_iff₀ he).mp hh
    linarith
  refine ⟨m,?_,?_⟩
  · intro l
    have hl : stepCost (Transport.toOp (P.op l)) ε R ≤ C :=
      Finset.single_le_sum (fun j _ => stepCost_nonneg (Transport.toOp (P.op j)) ε R hR)
        (Finset.mem_univ l)
    unfold BOSCode.q
    rw [mul_one_div]
    exact (div_le_iff₀ (Hardy.N_pos m)).2 (hl.trans hC'.le)
  · have hq : 0 ≤ BOSCode.q m := (BOSCode.q_pos m).le
    have hq1 := BOSCode.q_le_one m
    have hsq : BOSCode.q m^2 ≤ BOSCode.q m := by
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hq1)]
    rw [rhoError_scale]
    have hh : BOSCode.q m * B ≤ e := by
      unfold BOSCode.q
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ (Hardy.N_pos m)).2 hB'.le
    calc
      BOSCode.q m ^ 2 * rhoError d ε 1 R * R =
          BOSCode.q m ^ 2 * B := by dsimp [B]; ring
      _ ≤ BOSCode.q m * B := mul_le_mul_of_nonneg_right hsq hB
      _ ≤ e := hh

/- Paper: Theorem 97 "Realization bridge" (Section 1.6). -/
theorem modern_numeric_class_contract (A O : Type*) (ε : ℝ) (he : 0 < ε) :
    NumericClassContract A O (modernMember ε he) := by
  intro d P emb r R δ e hR hδ he'
  obtain ⟨m,hLocal,hRead⟩ := choose_joint_scale P ε R δ e hR hδ he'
  refine ⟨modernStack P emb r ε he m,⟨emb,r,m,rfl⟩,
    local_contract P emb r ε R δ he hR m hLocal,?_⟩
  intro u hu b
  exact (numeric_readout_error P emb r ε R he hR m u hu b).trans hRead

end Modern
end
end LTIntRelease.LTabs.A11
