/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernDenseDecoder

namespace LTIntRelease.Literature.ModernCausal.BOSCode
open scoped BigOperators
open Classical Hardy LocalMaps
noncomputable section

def q (i : ℕ) : ℝ := 1/N i
def sep (j : ℕ) : ℝ := 1/(N j*N (j+1))
def relu (x : ℝ) : ℝ := max 0 x

theorem q_pos (i : ℕ) : 0<q i := div_pos zero_lt_one (N_pos i)
theorem q_le_one (i : ℕ) : q i≤1 := by
  unfold q
  apply (div_le_iff₀ (N_pos i)).2
  unfold N
  linarith [(Nat.cast_nonneg i : (0:ℝ)≤(i:ℝ))]
theorem sep_pos (i : ℕ) : 0<sep i := div_pos zero_lt_one (mul_pos (N_pos _) (N_pos _))
theorem sep_le_one (i : ℕ) : sep i≤1 := by
  unfold sep
  apply (div_le_iff₀ (mul_pos (N_pos _) (N_pos _))).2
  have h1:1≤N i := by unfold N; linarith [(Nat.cast_nonneg i : (0:ℝ)≤(i:ℝ))]
  have h2:1≤N (i+1) := by
    unfold N; linarith [(Nat.cast_nonneg (i+1) : (0:ℝ)≤((i+1:ℕ):ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
theorem N_mono : Monotone N := by
  intro i j h
  unfold N
  exact add_le_add_right (by exact_mod_cast h) _
theorem q_antitone : Antitone q := by
  intro i j hij
  unfold q
  exact div_le_div_of_nonneg_left zero_le_one (N_pos i) (N_mono hij)
theorem N_succ (i : ℕ) : N (i+1)=N i+1 := by
  unfold N
  push_cast
  ring
theorem q_step (i : ℕ) : q i-q (i+1)=sep i := by
  unfold q sep
  rw [N_succ]
  field_simp [ne_of_gt (N_pos i),show N i+1≠0 by linarith [N_pos i]]
theorem sep_antitone : Antitone sep := by
  intro i j h
  unfold sep
  apply div_le_div_of_nonneg_left zero_le_one (mul_pos (N_pos _) (N_pos _))
  exact mul_le_mul (N_mono h) (N_mono (by omega : i+1≤j+1)) (N_pos _).le (N_pos _).le

theorem isolated_position (i j : ℕ) (h:i≠j) :
    sep j≤|q i-q j| := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hi : q (i+1)≥q j := q_antitone (by omega)
    have hh := sep_antitone (show i≤j by omega)
    rw [←q_step i] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr (q_antitone hlt.le))]
    linarith
  · have hi : q i≤q (j+1) := q_antitone (by omega)
    rw [←q_step j,abs_of_nonpos (sub_nonpos.mpr (q_antitone hgt.le))]
    linarith

def tent (c δ x : ℝ) : ℝ := relu (1-|x-c|/δ)
def tentHinges (c δ x : ℝ) : ℝ :=
  (relu (x-c+δ)-2*relu (x-c)+relu (x-c-δ))/δ

theorem tent_center (c δ : ℝ) : tent c δ c=1 := by
  norm_num [tent,relu]
theorem tent_outside (c δ x : ℝ) (hδ:0<δ) (h:δ≤|x-c|) : tent c δ x=0 := by
  unfold tent relu
  have h1 : 1≤|x-c|/δ := (le_div_iff₀ hδ).2 (by simpa using h)
  exact max_eq_left (by linarith)
theorem tent_hinges_eq (c δ x : ℝ) (hδ:0<δ) :
    tentHinges c δ x=tent c δ x := by
  unfold tentHinges tent relu
  by_cases h1:x≤c-δ
  · have h2 : x-c≤0 := by linarith
    rw [max_eq_left (show x-c+δ≤0 by linarith),max_eq_left h2,
      max_eq_left (show x-c-δ≤0 by linarith),abs_of_nonpos h2]
    have h3 : 1≤-(x-c)/δ := (le_div_iff₀ hδ).2 (by linarith)
    rw [max_eq_left (by linarith : 1- -(x-c)/δ≤0)]
    simp
  · by_cases h2:x≤c
    · rw [max_eq_right (show 0≤x-c+δ by linarith),
        max_eq_left (show x-c≤0 by linarith),max_eq_left (show x-c-δ≤0 by linarith),
        abs_of_nonpos (show x-c≤0 by linarith)]
      have h3 : -(x-c)/δ≤1 := (div_le_iff₀ hδ).2 (by linarith)
      rw [max_eq_right (by linarith : 0≤1- -(x-c)/δ)]
      field_simp [ne_of_gt hδ]
      ring
    · by_cases h3:x≤c+δ
      · rw [max_eq_right (show 0≤x-c+δ by linarith),
          max_eq_right (show 0≤x-c by linarith),max_eq_left (show x-c-δ≤0 by linarith),
          abs_of_nonneg (show 0≤x-c by linarith)]
        have h4 : (x-c)/δ≤1 := (div_le_iff₀ hδ).2 (by linarith)
        rw [max_eq_right (by linarith : 0≤1-(x-c)/δ)]
        field_simp [ne_of_gt hδ]
        ring
      · rw [max_eq_right (show 0≤x-c+δ by linarith),
          max_eq_right (show 0≤x-c by linarith),max_eq_right (show 0≤x-c-δ by linarith),
          abs_of_nonneg (show 0≤x-c by linarith)]
        have h4 : 1≤(x-c)/δ := (le_div_iff₀ hδ).2 (by linarith)
        rw [max_eq_left (by linarith : 1-(x-c)/δ≤0)]
        ring

def tokenFlag {A : Type*} [DecidableEq A] (a : A) (v : Option A) : ℝ :=
  if v=some a then 1 else 0
def tagHinge {A : Type*} [DecidableEq A] (a : A) (j i : ℕ) (s : ℕ→Option A) : ℝ :=
  tentHinges (q j+2) (sep j) (q i+2*tokenFlag a (s i))

-- Three ReLU units, one affine readout, no target-dependent oracle.
theorem tagHinge_exact {A : Type*} [DecidableEq A]
    (a : A) (j i : ℕ) (s : ℕ→Option A) :
    tagHinge a j i s=if i=j ∧ s i=some a then 1 else 0 := by
  unfold tagHinge
  rw [tent_hinges_eq _ _ _ (sep_pos _)]
  by_cases ha:s i=some a
  · by_cases hi:i=j
    · subst i
      simp [tokenFlag,ha,tent_center]
    · rw [if_neg (fun h=>hi h.1)]
      apply tent_outside _ _ _ (sep_pos _)
      simp only [tokenFlag,ha,if_true,mul_one]
      rw [show q i+2-(q j+2)=q i-q j by ring]
      exact isolated_position i j hi
  · rw [if_neg (fun h=>ha h.2)]
    apply tent_outside _ _ _ (sep_pos _)
    simp only [tokenFlag,ha,if_false,mul_zero,add_zero]
    have h : q i-(q j+2)≤0 := by linarith [q_le_one i,q_pos j]
    rw [abs_of_nonpos h]
    linarith [sep_le_one j,q_le_one i,q_pos j]

def tagMean {A : Type*} [DecidableEq A] (a : A) (j i : ℕ) (s : ℕ→Option A) : ℝ :=
  mean i (fun t=>tagHinge a j t s)
theorem tagMean_exact {A : Type*} [DecidableEq A]
    (a : A) (j i : ℕ) (s : ℕ→Option A) :
    tagMean a j i s=if j≤ i ∧ s j=some a then q i else 0 := by
  by_cases h:s j=some a
  · have he : (fun t=>tagHinge a j t s)=spike j := by
      funext t
      rw [tagHinge_exact]
      by_cases ht:t=j
      · subst t; simp [spike,h]
      · simp [spike,ht]
    unfold tagMean
    rw [he,mean_spike]
    simp [h,q]
  · have he : (fun t=>tagHinge a j t s)=fun _=>0 := by
      funext t
      rw [tagHinge_exact]
      by_cases ht:t=j
      · subst t; simp [h]
      · simp [ht]
    unfold tagMean
    rw [he]
    simp [h,mean]

-- Short word of length n is represented by its actual finite list of tags.
-- A positive linear score tests membership of those tags in the prefix.
def shortScore {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (i : ℕ) : ℝ :=
  ∑ j : Fin n,tagMean (p j) (j.val+1) i s

theorem shortScore_formula {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (i : ℕ) :
    shortScore n p s i=∑ j : Fin n,if j.val+1≤ i ∧ s (j.val+1)=some (p j) then q i else 0 := by
  unfold shortScore
  simp_rw [tagMean_exact]

theorem shortScore_le_n {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (i : ℕ) :
    shortScore n p s i≤(n:ℝ)*q i := by
  rw [shortScore_formula]
  calc
    _ ≤ ∑ _ : Fin n,q i := by
      apply Finset.sum_le_sum
      intro j _
      split
      · exact le_rfl
      · exact (q_pos i).le
    _ = _ := by simp

theorem shortScore_le_i {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (i : ℕ) :
    shortScore n p s i≤(i:ℝ)*q i := by
  rw [shortScore_formula]
  calc
    _ ≤ ∑ j : Fin n,if j.val< i then q i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj:j.val< i
      · rw [if_pos hj]
        split
        · exact le_rfl
        · exact (q_pos i).le
      · rw [if_neg hj,if_neg (fun h=>hj (by omega))]
    _ = ∑ j∈Finset.range n,if j< i then q i else 0 :=
      Fin.sum_univ_eq_sum_range (fun j=>if j< i then q i else 0) n
    _ ≤ (i:ℝ)*q i := by
      by_cases h:n≤ i
      · have he : (∑ j∈Finset.range n,if j< i then q i else 0)=(n:ℝ)*q i := by
          apply Eq.trans (Finset.sum_congr rfl (fun j hj=>if_pos (by have := Finset.mem_range.mp hj; omega)))
          simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (q_pos i).le
      · have hi:i≤n := by omega
        have he : (∑ j∈Finset.range n,if j< i then q i else 0)=
            ∑ j∈Finset.range i,if j< i then q i else 0 := by
          symm
          apply Finset.sum_subset (Finset.range_subset.mpr hi)
          intro j hn hj
          exact if_neg (fun hh=>hj (Finset.mem_range.mpr hh))
        rw [he]
        have he' : (∑ j∈Finset.range i,if j< i then q i else 0)=∑ _∈Finset.range i,q i :=
          Finset.sum_congr rfl (fun j hj=>if_pos (Finset.mem_range.mp hj))
        rw [he']
        simp

theorem shortScore_match {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (h:∀ j : Fin n,s (j.val+1)=some (p j)) :
    shortScore n p s n=(n:ℝ)*q n := by
  rw [shortScore_formula]
  have he : (∑ j : Fin n,if j.val+1≤n ∧ s (j.val+1)=some (p j) then q n else 0)
      =∑ _ : Fin n,q n := by
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos ⟨by have := j.isLt; omega,h j⟩]
  rw [he]
  simp

theorem shortScore_mismatch {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (j0 : Fin n) (h:s (j0.val+1)≠some (p j0)) :
    shortScore n p s n≤(n:ℝ)*q n-q n := by
  rw [shortScore_formula]
  let F : Fin n→ℝ := fun j=>if j.val+1≤n ∧ s (j.val+1)=some (p j) then q n else 0
  have hzero : F j0=0 := by simp [F,h]
  have hs := Finset.sum_erase_add (s:=(Finset.univ : Finset (Fin n))) F (Finset.mem_univ j0)
  rw [hzero,add_zero] at hs
  change (∑ j,F j)≤_
  rw [←hs]
  calc
    _ ≤ ∑ _∈(Finset.univ : Finset (Fin n)).erase j0,q n := by
      apply Finset.sum_le_sum
      intro j _
      unfold F
      split
      · exact le_rfl
      · exact (q_pos n).le
    _ = _ := by
      have hn : 0<n := lt_of_le_of_lt (Nat.zero_le _) j0.isLt
      simp [Finset.card_erase_of_mem (Finset.mem_univ j0),Nat.cast_sub (show 1≤n by omega)]
      ring

def ownScore (n : ℕ) : ℝ := (n:ℝ)*q n

theorem ownScore_eq (n : ℕ) : ownScore n=1-q n := by
  unfold ownScore q N
  field_simp [show (n:ℝ)+1≠0 by positivity]

-- Uniform separation from every other prefix, including arbitrarily long ones.
theorem shortScore_separated {A : Type*} [DecidableEq A] (n : ℕ) (hn:0<n)
    (p : Fin n→A) (s : ℕ→Option A) (i : ℕ)
    (h:i≠n ∨ ∃ j : Fin n,s (j.val+1)≠some (p j)) :
    shortScore n p s i≤ownScore n-sep n := by
  rcases lt_trichotomy i n with hi|hi|hi
  · have hs := shortScore_le_i n p s i
    have hgap := sep_antitone (show i≤n by omega)
    have hq := q_antitone (show i+1≤n by omega)
    rw [←q_step i] at hgap
    change shortScore n p s i≤ownScore n-sep n
    have he : (i:ℝ)*q i=1-q i := ownScore_eq i
    rw [he] at hs
    rw [ownScore_eq]
    linarith
  · subst i
    rcases h with hbad|⟨j,hj⟩
    · exact False.elim (hbad rfl)
    · have hs := shortScore_mismatch n p s j hj
      have hsep : sep n≤q n := by
        unfold sep q
        exact div_le_div_of_nonneg_left zero_le_one (N_pos n)
          (by have h1:1≤N (n+1) := by
                unfold N; linarith [(Nat.cast_nonneg (n+1) : (0:ℝ)≤((n+1:ℕ):ℝ))]
              nlinarith [mul_nonneg (N_pos n).le (sub_nonneg.mpr h1)])
      unfold ownScore
      linarith
  · have hs := shortScore_le_n n p s i
    have hq := mul_le_mul_of_nonneg_left (q_antitone (show n+1≤ i by omega))
      (by positivity : (0:ℝ)≤n)
    have hgap : sep n≤(n:ℝ)*sep n := by
      have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sep_pos n).le]
    rw [←q_step n] at hgap
    unfold ownScore
    linarith [q_step n]

def shortBump {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (i : ℕ) : ℝ :=
  relu (shortScore n p s i-(ownScore n-sep n))/sep n
theorem shortBump_match {A : Type*} [DecidableEq A] (n : ℕ) (p : Fin n→A)
    (s : ℕ→Option A) (h:∀ j : Fin n,s (j.val+1)=some (p j)) :
    shortBump n p s n=1 := by
  unfold shortBump ownScore
  rw [shortScore_match n p s h]
  rw [show (n:ℝ)*q n-((n:ℝ)*q n-sep n)=sep n by ring]
  rw [relu,max_eq_right (sep_pos n).le,div_self (ne_of_gt (sep_pos n))]
theorem shortBump_other {A : Type*} [DecidableEq A] (n : ℕ) (hn:0<n)
    (p : Fin n→A) (s : ℕ→Option A) (i : ℕ)
    (h:i≠n ∨ ∃ j : Fin n,s (j.val+1)≠some (p j)) :
    shortBump n p s i=0 := by
  unfold shortBump relu
  rw [max_eq_left (sub_nonpos.mpr (shortScore_separated n hn p s i h)),zero_div]

-- BOS itself is an ordinary input token, not a length oracle.
theorem bos_indicator_mean {A : Type*} (s : ℕ→A) (i : ℕ) :
    mean i (fun j=>if bosStream s j=none then 1 else 0)=q i := by
  have he : (fun j=>if bosStream s j=none then (1:ℝ) else 0)=spike 0 := by
    funext j
    cases j <;> simp [bosStream,spike]
  rw [he,mean_spike,if_pos (Nat.zero_le i),q]

end
end LTIntRelease.Literature.ModernCausal.BOSCode
