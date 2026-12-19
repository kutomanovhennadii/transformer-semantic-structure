/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.Basic

namespace LTIntRelease.Literature.CausalPrediction
open scoped BigOperators
open Classical
noncomputable section

-- Vocabulary size v+1. Position indices are zero-based.
abbrev Word (v : ℕ) := Fin (v+1)
abbrev Vec2 := ℝ × ℝ
abbrev Mat2 := Vec2 × Vec2
abbrev State := ℕ → Vec2

def add (x y : Vec2) : Vec2 := (x.1+y.1,x.2+y.2)
def smul (a : ℝ) (x : Vec2) : Vec2 := (a*x.1,a*x.2)
def dot (x y : Vec2) : ℝ := x.1*y.1+x.2*y.2
def mv (A : Mat2) (x : Vec2) : Vec2 := (dot A.1 x,dot A.2 x)
def zeroM : Mat2 := ((0,0),(0,0))
def idM : Mat2 := ((1,0),(0,1))
def line (t : ℝ) : Vec2 := (t,0)
def relu (t : ℝ) : ℝ := max 0 t

theorem add_zero (x : Vec2) : add x (0,0) = x := by
  rcases x with ⟨x,y⟩
  simp [add]

theorem mv_zero (x : Vec2) : mv zeroM x = (0,0) := by simp [mv,zeroM,dot]
theorem mv_id (x : Vec2) : mv idM x = x := by
  rcases x with ⟨x,y⟩
  simp [mv,idM,dot]

structure FF where
  U : Fin 3 → Vec2
  W : Fin 3 → Vec2
  b : Fin 3 → ℝ

def ffEval (F : FF) (x : Vec2) : Vec2 :=
  add x (∑ r : Fin 3, (F.W r).1 * relu (dot (F.U r) x + F.b r),
         ∑ r : Fin 3, (F.W r).2 * relu (dot (F.U r) x + F.b r))

def ffId : FF := ⟨fun _ => (0,0),fun _ => (0,0),fun _ => 0⟩

theorem ff_identity (x : Vec2) : ffEval ffId x = x := by
  simp [ffEval,ffId,add]

structure Attention where
  Q : Mat2
  K : Mat2
  V : Mat2
  O : Mat2

def score (A : Attention) (x y : Vec2) : ℝ :=
  dot (mv A.Q x) (mv A.K y) / Real.sqrt 2

def mask (i : ℕ) : Finset ℕ := Finset.range (i+1)
def den (A : Attention) (x : State) (i : ℕ) : ℝ :=
  ∑ j ∈ mask i, Real.exp (score A (x i) (x j))
def weight (A : Attention) (x : State) (i j : ℕ) : ℝ :=
  if j ∈ mask i then Real.exp (score A (x i) (x j)) / den A x i else 0

theorem den_pos (A : Attention) (x : State) (i : ℕ) : 0 < den A x i := by
  unfold den
  have hm : i ∈ mask i := by simp [mask]
  exact (Real.exp_pos _).trans_le
    (Finset.single_le_sum (fun j _ => (Real.exp_pos (score A (x i) (x j))).le) hm)

theorem weight_nonneg (A : Attention) (x : State) (i j : ℕ) :
    0 ≤ weight A x i j := by
  unfold weight
  split
  · exact div_nonneg (Real.exp_pos _).le (den_pos A x i).le
  · exact le_rfl

theorem weight_future (A : Attention) (x : State) (i j : ℕ) (h : i < j) :
    weight A x i j = 0 := by
  have hn : j ∉ mask i := by simp [mask]; omega
  simp [weight,hn]

theorem weight_sum (A : Attention) (x : State) (i : ℕ) :
    (∑ j ∈ mask i, weight A x i j) = 1 := by
  calc
    _ = ∑ j ∈ mask i, Real.exp (score A (x i) (x j)) / den A x i := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [weight,hj]
    _ = 1 := by
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (den_pos A x i))

def attEval (A : Attention) (x : State) : State := fun i =>
  add (x i) (mv A.O
    (∑ j ∈ mask i, weight A x i j * (mv A.V (x j)).1,
     ∑ j ∈ mask i, weight A x i j * (mv A.V (x j)).2))

def attId : Attention := ⟨zeroM,zeroM,zeroM,zeroM⟩
def attUniform : Attention := ⟨zeroM,zeroM,idM,idM⟩

theorem attention_identity (x : State) : attEval attId x = x := by
  funext i
  simp [attEval,attId,mv_zero,add]

theorem zero_score (x y : Vec2) : score attUniform x y = 0 := by
  simp [score,attUniform,mv_zero,dot]

theorem uniform_den (x : State) (i : ℕ) :
    den attUniform x i = (i+1 : ℕ) := by
  simp [den,zero_score,mask]

theorem uniform_weight (x : State) (i j : ℕ) (h : j ∈ mask i) :
    weight attUniform x i j = 1/((i+1 : ℕ) : ℝ) := by
  simp [weight,h,zero_score,uniform_den]

theorem uniform_attention (x : State) (i : ℕ) :
    attEval attUniform x i =
      add (x i)
        ((∑ j ∈ mask i, (x j).1)/((i+1 : ℕ) : ℝ),
         (∑ j ∈ mask i, (x j).2)/((i+1 : ℕ) : ℝ)) := by
  unfold attEval
  rw [show attUniform.O = idM from rfl,mv_id]
  congr 1
  apply Prod.ext
  · change (∑ j ∈ mask i, weight attUniform x i j * (mv idM (x j)).1) = _
    simp only [mv_id]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [uniform_weight _ _ _ hj]
    ring
  · change (∑ j ∈ mask i, weight attUniform x i j * (mv idM (x j)).2) = _
    simp only [mv_id]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [uniform_weight _ _ _ hj]
    ring

-- Locality is proved for arbitrary weights, not just the uniform witness.
def Agree (x y : State) (i : ℕ) : Prop := ∀ j ≤ i, x j = y j

theorem attention_prefix (A : Attention) (x y : State) (i : ℕ)
    (h : Agree x y i) : Agree (attEval A x) (attEval A y) i := by
  intro k hk
  have hkx := h k hk
  have hj : ∀ j ∈ mask k, x j = y j := by
    intro j hj
    apply h j
    have hle : j ≤ k := by simpa [mask,Nat.lt_succ_iff] using hj
    exact hle.trans hk
  have hd : den A x k = den A y k := by
    unfold den
    apply Finset.sum_congr rfl
    intro j hjm
    rw [hkx,hj j hjm]
  have hw : ∀ j ∈ mask k, weight A x k j = weight A y k j := by
    intro j hm
    simp [weight,hm,hkx,hj j hm,hd]
  unfold attEval
  rw [hkx]
  congr 1
  apply congrArg (mv A.O)
  apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;>
    apply Finset.sum_congr rfl <;> intro j hm <;>
    rw [hw j hm,hj j hm]

structure Block where
  att : Attention
  ff : FF

def ffOnly (F : FF) : Block := ⟨attId,F⟩
def uniformBlock : Block := ⟨attUniform,ffId⟩
def blockEval (B : Block) (x : State) : State := fun i => ffEval B.ff (attEval B.att x i)
def run : List Block → State → State
  | [], x => x
  | B::Bs,x => run Bs (blockEval B x)

theorem block_ff (F : FF) (x : State) :
    blockEval (ffOnly F) x = fun i => ffEval F (x i) := by
  funext i
  simp [blockEval,ffOnly,attention_identity]

theorem block_uniform (x : State) : blockEval uniformBlock x = attEval attUniform x := by
  funext i
  simp [blockEval,uniformBlock,ff_identity]

theorem run_append (a b : List Block) (x : State) :
    run (a++b) x = run b (run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons B a ih =>
    simp only [List.cons_append,run]
    exact ih _

theorem block_prefix (B : Block) (x y : State) (i : ℕ) (h : Agree x y i) :
    Agree (blockEval B x) (blockEval B y) i := by
  intro j hj
  unfold blockEval
  rw [attention_prefix B.att x y i h j hj]

theorem run_prefix (Bs : List Block) (x y : State) (i : ℕ) (h : Agree x y i) :
    Agree (run Bs x) (run Bs y) i := by
  induction Bs generalizing x y with
  | nil => exact h
  | cons B Bs ih =>
    exact ih _ _ (block_prefix B x y i h)

def tok {v : ℕ} (p : List (Word v)) (i : ℕ) : Word v :=
  (p[i]?).getD 0
def number {v : ℕ} (a : Word v) : ℝ := (a.val : ℝ)+1
def lastIndex {v : ℕ} (p : List (Word v)) : ℕ := p.length-1

structure Model (v m : ℕ) where
  token : Word v → Vec2
  position : Fin m → Vec2
  blocks : List Block
  head : Word v → Vec2

def input {v m : ℕ} (M : Model v m) (p : List (Word v)) : State := fun i =>
  add (M.token (tok p i)) (if h : i < m then M.position ⟨i,h⟩ else (0,0))

-- Nat-indexed state is a totalized finite sequence: only indices < p.length
-- are read in forward, by mask. No prefix callbacks or target table in eval.
def forward {v m : ℕ} (M : Model v m) (p : List (Word v)) :
    Fin p.length → Vec2 := fun i => run M.blocks (input M p) i.val

def logits {v m : ℕ} (M : Model v m) (p : List (Word v)) (a : Word v) : ℝ :=
  dot (M.head a) (run M.blocks (input M p) (lastIndex p))

theorem forward_last {v m : ℕ} (M : Model v m) (p : List (Word v))
    (h : p ≠ []) (a : Word v) :
    logits M p a = dot (M.head a) (forward M p ⟨lastIndex p,by
      have hp : 0 < p.length := List.length_pos.mpr h
      unfold lastIndex
      omega⟩) := rfl

theorem prefix_noninterference {v m : ℕ} (M : Model v m)
    (p q : List (Word v)) (i : ℕ) (hi : i < p.length)
    (h : ∀ j ≤ i, tok p j = tok q j) (hq : i < q.length) :
    forward M p ⟨i,hi⟩ = forward M q ⟨i,hq⟩ := by
  apply run_prefix M.blocks (input M p) (input M q) i
  · intro j hj
    simp [input,h j hj]
  · exact le_rfl

def Winner {v : ℕ} (z : Word v → ℝ) (a : Word v) : Prop :=
  ∀ b, b ≠ a → z b < z a

theorem winner_unique {v : ℕ} (z : Word v → ℝ) (a b : Word v)
    (ha : Winner z a) (hb : Winner z b) : a = b := by
  by_contra h
  exact (not_lt_of_ge (ha b (Ne.symm h)).le) (hb a h)

theorem max_exists {v : ℕ} (z : Word v → ℝ) : ∃ a, ∀ b, z b ≤ z a := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Word v))
    z Finset.univ_nonempty
  exact ⟨a,fun b => ha b (Finset.mem_univ b)⟩

def greedy {v m : ℕ} (M : Model v m) (p : List (Word v)) : Word v :=
  Classical.choose (max_exists (logits M p))

theorem greedy_max {v m : ℕ} (M : Model v m) (p : List (Word v)) (b : Word v) :
    logits M p b ≤ logits M p (greedy M p) :=
  Classical.choose_spec (max_exists (logits M p)) b

theorem greedy_of_winner {v m : ℕ} (M : Model v m) (p : List (Word v)) (a : Word v)
    (h : Winner (logits M p) a) : greedy M p = a := by
  by_contra hn
  exact (not_lt_of_ge (greedy_max M p a)) (h _ hn)

def probability {v : ℕ} (z : Word v → ℝ) (a : Word v) : ℝ :=
  Real.exp (z a) / ∑ b, Real.exp (z b)

theorem output_den_pos {v : ℕ} (z : Word v → ℝ) : 0 < ∑ b, Real.exp (z b) := by
  exact (Real.exp_pos (z 0)).trans_le
    (Finset.single_le_sum (fun b _ => (Real.exp_pos (z b)).le) (Finset.mem_univ 0))

theorem probability_pos {v : ℕ} (z : Word v → ℝ) (a : Word v) :
    0 < probability z a := div_pos (Real.exp_pos _) (output_den_pos z)

theorem probability_sum {v : ℕ} (z : Word v → ℝ) : (∑ a, probability z a) = 1 := by
  simp only [probability,← Finset.sum_div]
  exact div_self (ne_of_gt (output_den_pos z))

theorem probability_le_one {v : ℕ} (z : Word v → ℝ) (a : Word v) :
    probability z a ≤ 1 := by
  unfold probability
  apply (div_le_iff₀ (output_den_pos z)).2
  simpa using (Finset.single_le_sum (fun b _ => (Real.exp_pos (z b)).le)
    (Finset.mem_univ a) : Real.exp (z a) ≤ ∑ b : Word v, Real.exp (z b))

theorem probability_lt_one {v : ℕ} (hv : 0 < v) (z : Word v → ℝ) (a : Word v) :
    probability z a < 1 := by
  have hother : ∃ b : Word v, b ≠ a := by
    by_cases ha : a = 0
    · refine ⟨⟨1,by omega⟩,?_⟩
      intro he
      have hh := congrArg Fin.val (he.trans ha)
      simp at hh
    · exact ⟨0,Ne.symm ha⟩
  obtain ⟨b,hb⟩ := hother
  let S : Finset (Word v) := Finset.univ.erase a
  have hbm : b ∈ S := by simp [S,hb]
  have hpos : 0 < ∑ j ∈ S, Real.exp (z j) :=
    (Real.exp_pos _).trans_le
      (Finset.single_le_sum (fun j _ => (Real.exp_pos (z j)).le) hbm)
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Word v)))
    (f := fun j => Real.exp (z j)) (Finset.mem_univ a)
  change (∑ j ∈ S, Real.exp (z j)) + Real.exp (z a) = _ at hs
  unfold probability
  apply (div_lt_iff₀ (output_den_pos z)).2
  linarith

def GreedyFits {v m : ℕ} (M : Model v m) (D : Finset (List (Word v)))
    (target : List (Word v) → Word v) : Prop :=
  ∀ p ∈ D, Winner (logits M p) (target p)

theorem conflict {v m : ℕ} (M : Model v m) (p : List (Word v))
    (a b : Word v) (hne : a ≠ b) :
    ¬ (Winner (logits M p) a ∧ Winner (logits M p) b) := by
  rintro ⟨ha,hb⟩
  exact hne (winner_unique _ _ _ ha hb)

end
end LTIntRelease.Literature.CausalPrediction
