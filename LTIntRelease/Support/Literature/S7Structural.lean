/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.S5RBridge
import LTIntRelease.Support.Literature.S4RBridge

namespace LTIntRelease.Literature.ModernCausal.S7
open scoped BigOperators
open Classical Hardy HeadKernel DenseHeads DenseDecoder LocalMaps
noncomputable section

-- Alignment slots: an entire block is bypassed, including post-norm.
def skipBlock (d : ℕ) : Block d where
  count := 0
  heads := Fin.elim0
  attNorm := LocalMaps.identity
  attBias := fun _ => 0
  afterAtt := LocalMaps.identity
  ffNorm := LocalMaps.identity
  ff := fun _ => constant 0
  afterFF := LocalMaps.identity

theorem skip_eval {d : ℕ} (x : State d) :
    blockEval (skipBlock d) x = x := by
  funext i c
  simp [skipBlock,blockEval,postMap,ffResidual,attResidual,headSum,
    LocalMaps.identity,evalMap,compose,composeScalar,coord,constant,LocalMaps.add]

-- Gates remove an entire output contribution; retained heads are unchanged.
-- The padded representation does not itself count physically stored parameters.
def gateHead {d : ℕ} (h : Head d) (keep : Bool) : Head d :=
  if keep then h else { h with out := fun _ => constant 0 }

def maskBlock {d : ℕ} (B : Block d) (keep : Fin B.count → Bool) : Block d :=
  { B with heads := fun h => gateHead (B.heads h) (keep h) }

theorem gate_eval {d : ℕ} (h : Head d) (k : Bool) (x : State d) (i : ℕ) (c : Fin d) :
    headEval (gateHead h k) x i c =
      if k then headEval h x i c else 0 := by
  cases k <;> simp [gateHead,headEval,evalMap,constant]

theorem mask_attention_defect {d : ℕ} (B : Block d) (keep : Fin B.count → Bool)
    (x : State d) (i : ℕ) (c : Fin d) :
    attResidual (maskBlock B keep) x i c - attResidual B x i c =
      ∑ h, if keep h then 0 else -headEval (B.heads h) (normalized B x) i c := by
  have hs : headSum (maskBlock B keep) x i c - headSum B x i c =
      ∑ h, if keep h then 0 else -headEval (B.heads h) (normalized B x) i c := by
    change (∑ h : Fin B.count, headEval (gateHead (B.heads h) (keep h))
        (normalized B x) i c) - (∑ h : Fin B.count,
        headEval (B.heads h) (normalized B x) i c) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [gate_eval]
    cases keep h <;> simp
  change (x i c + headSum (maskBlock B keep) x i c + B.attBias c) -
      (x i c + headSum B x i c + B.attBias c) = _
  linarith only [hs]

theorem mask_postMap {d : ℕ} (B : Block d) (keep : Fin B.count → Bool) :
    postMap (maskBlock B keep) = postMap B := rfl

theorem mask_all_kept {d : ℕ} (B : Block d) :
    maskBlock B (fun _ => true) = B := by
  cases B
  simp [maskBlock,gateHead]

-- The variant has the same residual dimension and aligned depth.
-- No claim about an independently trained smaller network.
def gatedModel {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (layers : Fin M.depth → Bool)
    (heads : (l : Fin M.depth) → Fin (M.blocks l).count → Bool) : Model A O d :=
  { M with blocks := fun l =>
      if layers l then maskBlock (M.blocks l) (heads l) else skipBlock d }

theorem gated_interface {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (layers : Fin M.depth → Bool)
    (heads : (l : Fin M.depth) → Fin (M.blocks l).count → Bool) :
    (gatedModel M layers heads).depth = M.depth ∧
    (gatedModel M layers heads).embed = M.embed ∧
    (gatedModel M layers heads).pos = M.pos ∧
    (gatedModel M layers heads).readout = M.readout := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Local discrepancies use the perturbed state, not a frozen attention matrix.
def layerAt {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (l : ℕ) (x : State d) : State d :=
  if h : l < M.depth then blockEval (M.blocks ⟨l,h⟩) x else x

theorem states_step_eq {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (s : ℕ → A) (l : ℕ) :
    states M s (l+1) = layerAt M l (states M s l) := by
  by_cases h : l < M.depth <;> simp [states,layerAt,h]

theorem delta_triangle {I : Type*} [Fintype I] (x y z : I → ℝ) :
    l1Delta x z ≤ l1Delta x y + l1Delta y z := by
  unfold l1Delta
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun c _ => abs_sub_triangle (x c) (y c) (z c))

def err {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (l i : ℕ) : ℝ :=
  l1Delta (states P s l i) (states M s l i)

def defect {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (l i : ℕ) : ℝ :=
  l1Delta (layerAt P l (states P s l) i) (layerAt M l (states P s l) i)

def commonRadius {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (l : ℕ) : ℝ := max (radius M l) (radius P l)

theorem common_nonneg {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (l : ℕ) : 0 ≤ commonRadius M P l :=
  (radius_nonneg M l).trans (le_max_left _ _)

theorem common_states {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (l i : ℕ) :
    Cube (commonRadius M P l) (states M s l i) ∧
    Cube (commonRadius M P l) (states P s l i) := by
  constructor
  · intro c
    exact (states_bound M s l i c).trans (le_max_left _ _)
  · intro c
    exact (states_bound P s l i c).trans (le_max_right _ _)

def coeffA {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (l : ℕ) : ℝ :=
  if h : l < M.depth then blockLocal (M.blocks ⟨l,h⟩) (commonRadius M P l) else 1

def coeffB {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (l : ℕ) : ℝ :=
  if h : l < M.depth then blockMean (M.blocks ⟨l,h⟩) (commonRadius M P l) else 0

theorem coeff_nonneg {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (l : ℕ) :
    0 ≤ coeffA M P l ∧ 0 ≤ coeffB M P l := by
  by_cases h : l < M.depth
  · simpa [coeffA,coeffB,h] using
      And.intro (blockLocal_nonneg (M.blocks ⟨l,h⟩) _ (common_nonneg M P l))
        (blockMean_nonneg (M.blocks ⟨l,h⟩) _ (common_nonneg M P l))
  · simp [coeffA,coeffB,h]

theorem exact_step_split {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (l i : ℕ) (c : Fin d) :
    states P s (l+1) i c - states M s (l+1) i c =
      (layerAt M l (states P s l) i c - layerAt M l (states M s l) i c) +
      (layerAt P l (states P s l) i c - layerAt M l (states P s l) i c) := by
  rw [states_step_eq P s l,states_step_eq M s l]
  ring

theorem forced_step {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (l i : ℕ) :
    err M P s (l+1) i ≤ defect M P s l i +
      (coeffA M P l * err M P s l i +
        coeffB M P l * mean i (err M P s l)) := by
  have he : err M P s (l+1) i ≤ defect M P s l i +
      l1Delta (layerAt M l (states P s l) i) (layerAt M l (states M s l) i) := by
    unfold err defect
    rw [states_step_eq P s l,states_step_eq M s l]
    exact delta_triangle _ _ _
  apply he.trans
  apply add_le_add_left
  by_cases h : l < M.depth
  · simpa [layerAt,coeffA,coeffB,h,err] using
      block_delta (M.blocks ⟨l,h⟩) (commonRadius M P l)
        (common_nonneg M P l) (states P s l) (states M s l)
        (fun j => (common_states M P s l j).2)
        (fun j => (common_states M P s l j).1) i
  · simp [layerAt,coeffA,coeffB,h,err]

-- Positive inhomogeneous recurrence, retaining the causal positional operator.
def envelope (a b : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (e0 : ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0 => e0
  | l+1 => fun i => r l i + (a l * envelope a b r e0 l i +
      b l * mean i (envelope a b r e0 l))

theorem envelope_bound {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (r : ℕ → ℕ → ℝ) (e0 : ℕ → ℝ)
    (h0 : ∀ i, err M P s 0 i ≤ e0 i)
    (hr : ∀ l i, defect M P s l i ≤ r l i) (l : ℕ) :
    ∀ i, err M P s l i ≤ envelope (coeffA M P) (coeffB M P) r e0 l i := by
  induction l with
  | zero => exact h0
  | succ l ih =>
    intro i
    apply (forced_step M P s l i).trans
    change _ ≤ r l i + (coeffA M P l * envelope (coeffA M P) (coeffB M P) r e0 l i +
        coeffB M P l * mean i (envelope (coeffA M P) (coeffB M P) r e0 l))
    exact add_le_add (hr l i) (add_le_add
      (mul_le_mul_of_nonneg_left (ih i) (coeff_nonneg M P l).1)
      (mul_le_mul_of_nonneg_left (mean_mono_local i _ _ (fun j _ => ih j))
        (coeff_nonneg M P l).2))

theorem gated_initial_zero {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (layers : Fin M.depth → Bool)
    (heads : (l : Fin M.depth) → Fin (M.blocks l).count → Bool)
    (s : ℕ → A) (i : ℕ) :
    err M (gatedModel M layers heads) s 0 i = 0 := by
  change l1Delta (input M s i) (input M s i) = 0
  exact delta_self _

theorem mean_constant (i : ℕ) (c : ℝ) : mean i (fun _ => c) = c := by
  unfold mean
  rw [Finset.sum_const,nsmul_eq_mul,card_mask]
  field_simp [ne_of_gt (N_pos i)]

-- Scalar uniform budget when r_l is a uniform bound on all affected positions.
def uniformBudget (a b e : ℕ → ℝ) (u : ℝ) : ℕ → ℝ
  | 0 => u
  | l+1 => e l + (a l + b l) * uniformBudget a b e u l

theorem uniform_envelope (a b e : ℕ → ℝ) (u : ℝ)
    (l : ℕ) :
    ∀ i, envelope a b (fun k _ => e k) (fun _ => u) l i =
      uniformBudget a b e u l := by
  induction l with
  | zero => intro i; rfl
  | succ l ih =>
    intro i
    have hfun : envelope a b (fun k _ => e k) (fun _ => u) l =
        fun _ => uniformBudget a b e u l := funext ih
    simp only [envelope,uniformBudget,hfun,mean_constant]
    ring

-- Readout comparison with a common actual readout and aligned final layer.
theorem readout_error {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M P : Model A O d) (s : ℕ → A) (i : ℕ) (a : O)
    (hdepth : P.depth = M.depth) (hread : P.readout = M.readout) :
    |logits P s i a - logits M s i a| ≤
      mapLip M.readout (commonRadius M P M.depth) * err M P s M.depth i := by
  unfold logits err
  rw [hdepth,hread]
  exact (coord_le_delta _ _ a).trans (map_delta M.readout _
    (common_nonneg M P M.depth) _ _
    (common_states M P s M.depth i).2 (common_states M P s M.depth i).1)

theorem gated_logit_bound {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (layers : Fin M.depth → Bool)
    (heads : (l : Fin M.depth) → Fin (M.blocks l).count → Bool)
    (s : ℕ → A) (r : ℕ → ℕ → ℝ)
    (hr : ∀ l i, defect M (gatedModel M layers heads) s l i ≤ r l i)
    (i : ℕ) (a : O) :
    |logits (gatedModel M layers heads) s i a - logits M s i a| ≤
      mapLip M.readout (commonRadius M (gatedModel M layers heads) M.depth) *
      envelope (coeffA M (gatedModel M layers heads))
        (coeffB M (gatedModel M layers heads)) r (fun _ => 0) M.depth i := by
  apply (readout_error M (gatedModel M layers heads) s i a rfl rfl).trans
  exact mul_le_mul_of_nonneg_left
    (envelope_bound M (gatedModel M layers heads) s r (fun _ => 0)
      (fun j => (gated_initial_zero M layers heads s j).le) hr M.depth i)
    (mapLip_nonneg _ _ (common_nonneg M (gatedModel M layers heads) M.depth))

theorem gated_winner {A : Type*} {O : Type} [Fintype A] [Fintype O] {d : ℕ}
    (M : Model A O d) (layers : Fin M.depth → Bool)
    (heads : (l : Fin M.depth) → Fin (M.blocks l).count → Bool)
    (s : ℕ → A) (r : ℕ → ℕ → ℝ)
    (hr : ∀ l i, defect M (gatedModel M layers heads) s l i ≤ r l i)
    (i : ℕ) (a : O) (γ : ℝ)
    (hm : Margin (logits M s i) a γ)
    (hg : 2 * (mapLip M.readout (commonRadius M (gatedModel M layers heads) M.depth) *
      envelope (coeffA M (gatedModel M layers heads))
        (coeffB M (gatedModel M layers heads)) r (fun _ => 0) M.depth i) < γ) :
    FiniteIdeal.strictWinner (logits (gatedModel M layers heads) s i) a := by
  exact S5R.winner_after_logit_change _ _ a γ _ hm
    (fun b => gated_logit_bound M layers heads s r hr i b) hg


-- Structural and parameter interventions can be functionally identical.
def zeroAffineHead {d : ℕ} (h : Head d) : Head d :=
  { h with out := affine (fun _ _ => 0) (fun _ => 0) }

theorem head_zeroing_equiv {d : ℕ} (h : Head d) (x : State d)
    (i : ℕ) (c : Fin d) :
    headEval (zeroAffineHead h) x i c = headEval (gateHead h false) x i c := by
  rw [gate_eval]
  simp [zeroAffineHead,headEval,affine_eval]

theorem all_heads_vs_skip {d : ℕ} (B : Block d)
    (hb : ∀ c, B.attBias c = 0)
    (hp : ∀ y : V d, evalMap (postMap B) y = y)
    (x : State d) :
    blockEval (maskBlock B (fun _ => false)) x = blockEval (skipBlock d) x := by
  rw [skip_eval]
  funext i c
  have ha : attResidual (maskBlock B (fun _ => false)) x i = x i := by
    funext k
    have hs : headSum (maskBlock B (fun _ => false)) x i k = 0 := by
      change (∑ h : Fin B.count, headEval (gateHead (B.heads h) false)
        (normalized B x) i k) = 0
      simp [gate_eval]
    change x i k + headSum (maskBlock B (fun _ => false)) x i k + B.attBias k = x i k
    rw [hs,hb k]
    ring
  change evalMap (postMap (maskBlock B (fun _ => false)))
    (attResidual (maskBlock B (fun _ => false)) x i) c = x i c
  rw [mask_postMap,ha,hp]

-- General exact decomposition at a common state, not a causal identification.
theorem local_defect_split {I : Type*} (T S U : I → ℝ) (c : I) :
    U c - T c = (S c - T c) + (U c - S c) := by ring

-- Finite weighted observations; normalized weights describe an empirical law.
-- The units/normalization are part of the protocol, not an assumed noise law.
def defectEnergy {I : Type*} [Fintype I] (w r : I → ℝ) : ℝ :=
  ∑ i, w i * (r i)^2

def crossMoment {I : Type*} [Fintype I] (w r t : I → ℝ) : ℝ :=
  ∑ i, w i * (2 * r i * t i)

theorem energy_nonneg {I : Type*} [Fintype I] (w r : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ defectEnergy w r := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg (r i)))

theorem energy_add {I : Type*} [Fintype I] (w r t : I → ℝ) :
    defectEnergy w (fun i => r i + t i) =
      defectEnergy w r + defectEnergy w t + crossMoment w r t := by
  unfold defectEnergy crossMoment
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_sign_invariant {I : Type*} [Fintype I] (w r : I → ℝ) :
    defectEnergy w (fun i => -r i) = defectEnergy w r := by
  unfold defectEnergy
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_cancel {I : Type*} [Fintype I] (w r : I → ℝ) :
    defectEnergy w (fun i => r i + (-r i)) = 0 := by
  simp [defectEnergy]

-- Squared RMS of the actual local defect, measured on declared sample states.
def sampledEnergy {K : Type*} [Fintype K] {d : ℕ}
    (w : K → ℝ) (r : K → V d) : ℝ :=
  ∑ k, w k * ((∑ c, (r k c)^2) / (d : ℝ))

theorem sampledEnergy_nonneg {K : Type*} [Fintype K] {d : ℕ}
    (w : K → ℝ) (r : K → V d) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ sampledEnergy w r := by
  unfold sampledEnergy
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (hw k) (div_nonneg
    (Finset.sum_nonneg (fun c _ => sq_nonneg (r k c))) (by positivity))

-- Observable defect from the ideal next-token distribution (point mass).
def idealDeficit {O : Type*} [Fintype O] (z : O → ℝ) (a : O) : ℝ :=
  1 - Stochastic.softmax z a

theorem idealDeficit_nonneg {O : Type*} [Fintype O] [Nonempty O]
    (z : O → ℝ) (a : O) : 0 ≤ idealDeficit z a := by
  unfold idealDeficit Stochastic.softmax
  have h := Finset.single_le_sum
    (f := fun b : O => Real.exp (z b))
    (fun b _ => (Real.exp_pos (z b)).le) (Finset.mem_univ a)
  exact sub_nonneg.mpr ((div_le_one (Stochastic.softmax_den_pos z)).2 h)

-- A finite reference margin gives a quantitative connection to ideal accuracy.
-- This is a one-step bound, not a word-error identity.
theorem idealDeficit_after_change {O : Type} [Fintype O] [Nonempty O]
    (z w : O → ℝ) (a : O) (γ e : ℝ) (hm : Margin z a γ)
    (he : ∀ b, |w b - z b| ≤ e) :
    idealDeficit w a ≤ (Fintype.card O : ℝ) * Real.exp (-(γ - 2*e)) :=
  Risk.softmax_error_bound w a (γ - 2*e)
    (S5R.margin_after_logit_change z w a γ e hm he)

-- Ideal reference is defined at output level, not by convergence of logits
-- or an unproved alignment of internal spaces of increasing-width models.
theorem ideal_reference_family {A O : Type} [Fintype A] [Fintype O]
    [DecidableEq A] [DecidableEq O] [Nonempty A] [Nonempty O]
    (D : ℕ → Finset (List A)) (hD : ∀ n p, p ∈ D n → 0 < p.length)
    (hmono : ∀ n k, n ≤ k → D n ⊆ D k)
    (f : List A → O) (g : A → O) (ε : ℝ) (he : 0 < ε) :
    ∃ M : (n : ℕ) → Model (Option A) O
        (FiniteReference.dim A O (FiniteIdeal.tableBound (D n))+1),
      ∀ p, (∃ n, p ∈ D n) →
        ∀ η : ℝ, 0 < η → ∃ k, ∀ n ≥ k,
          0 ≤ idealDeficit (FiniteIdeal.listLogits (M n) p) (f p) ∧
          idealDeficit (FiniteIdeal.listLogits (M n) p) (f p) < η := by
  obtain ⟨M,hM⟩ := S4R.pointwise_reference D hD hmono f g ε he
  refine ⟨M,?_⟩
  intro p hp η hη
  obtain ⟨k,hk⟩ := (hM p hp).2 η hη
  refine ⟨k,?_⟩
  intro n hn
  refine ⟨idealDeficit_nonneg _ _,?_⟩
  unfold idealDeficit
  linarith only [hk n hn]

-- Compose the actual structural propagation bound with the ideal error bound.
theorem gated_idealDeficit {A O : Type} [Fintype A] [Fintype O] [Nonempty O]
    {d : ℕ} (M : Model A O d) (layers : Fin M.depth → Bool)
    (heads : (l : Fin M.depth) → Fin (M.blocks l).count → Bool)
    (s : ℕ → A) (r : ℕ → ℕ → ℝ)
    (hr : ∀ l i, defect M (gatedModel M layers heads) s l i ≤ r l i)
    (i : ℕ) (a : O) (γ : ℝ) (hm : Margin (logits M s i) a γ) :
    idealDeficit (logits (gatedModel M layers heads) s i) a ≤
      (Fintype.card O : ℝ) * Real.exp (-(γ - 2 *
        (mapLip M.readout (commonRadius M (gatedModel M layers heads) M.depth) *
          envelope (coeffA M (gatedModel M layers heads))
            (coeffB M (gatedModel M layers heads)) r (fun _ => 0) M.depth i))) := by
  apply idealDeficit_after_change (logits M s i) _ a γ _ hm
  intro b
  exact gated_logit_bound M layers heads s r hr i b


end
end LTIntRelease.Literature.ModernCausal.S7
