/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeJointApprox

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

def treeSignContrast (u : ℝ) : ℝ := Real.log (1+u)-Real.log (1-u)

theorem tree_sign_contrast_strict (u w : ℝ) (hu : |u|<1) (hw : |w|<1)
    (h : u<w) : treeSignContrast u<treeSignContrast w := by
  have h₁:=Real.log_lt_log (show 0<1+u by linarith [(abs_lt.mp hu).1])
    (show 1+u<1+w by linarith)
  have h₂:=Real.log_lt_log (show 0<1-w by linarith [(abs_lt.mp hw).2])
    (show 1-w<1-u by linarith)
  unfold treeSignContrast
  linarith

theorem tree_sign_contrast_error {m : ℕ} (hm : 0< m) (f : LearnedToken m→ℝ)
    (u eta : ℝ) (H : ∀ a,|f a-treeIdealLogit u a|≤eta) :
    |(f (true,⟨0,hm⟩)-f (false,⟨0,hm⟩))-treeSignContrast u|≤2*eta := by
  have ht:=H (true,⟨0,hm⟩)
  have hf:=H (false,⟨0,hm⟩)
  simp [treeIdealLogit,bitSign] at ht hf
  apply abs_le.mpr
  unfold treeSignContrast
  rw [sub_eq_add_neg (1:ℝ) u]
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
    (abs_le.mp hf).1,(abs_le.mp hf).2]

theorem tree_synonym_softmax_contrast {m : ℕ} (hm : 0< m)
    (f : LearnedToken m→ℝ) (H : ∀ a b,a.1=b.1→f a=f b) :
    letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
    softmaxLaw f (true,⟨0,hm⟩)=
      1/((m:ℝ)*(1+Real.exp (-(f (true,⟨0,hm⟩)-f (false,⟨0,hm⟩))))) := by
  letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
  let a : Fin m:=⟨0,hm⟩
  have Hsum : expTotal f=(m:ℝ)*(Real.exp (f (false,a))+Real.exp (f (true,a))) := by
    unfold expTotal
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have he (b : Bool) (j : Fin m) : f (b,j)=f (b,a):=H _ _ rfl
    simp_rw [he]
    simp [nsmul_eq_mul]
    ring
  unfold softmaxLaw
  rw [Hsum]
  change Real.exp (f (true,a))/((m:ℝ)*(Real.exp (f (false,a))+Real.exp (f (true,a))))=_
  rw [neg_sub,Real.exp_sub]
  have hT:=Real.exp_pos (f (true,a))
  have hF:=Real.exp_pos (f (false,a))
  have hM : 0<(m:ℝ):=by exact_mod_cast hm
  field_simp
  <;> ring

theorem tree_synonym_probability_strict {m : ℕ} (hm : 0< m)
    (f g : LearnedToken m→ℝ)
    (hf : ∀ a b,a.1=b.1→f a=f b) (hg : ∀ a b,a.1=b.1→ g a=g b)
    (h : f (true,⟨0,hm⟩)-f (false,⟨0,hm⟩)<
      g (true,⟨0,hm⟩)-g (false,⟨0,hm⟩)) :
    letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
    softmaxLaw f (true,⟨0,hm⟩)<softmaxLaw g (true,⟨0,hm⟩) := by
  letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
  rw [tree_synonym_softmax_contrast hm f hf,tree_synonym_softmax_contrast hm g hg]
  apply one_div_lt_one_div_of_lt (by positivity)
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hm)
  exact add_lt_add_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) 1

-- Same fixed text, same physical weights, only the marked write values change.

theorem tree_group_exact_margin_positive {m : ℕ} (t : LearnedTree)
    (R rho : ℝ) (hR : 0≤R∧R<1) (hr : 0<rho∧rho≤R)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool)
    (hv : v∈learnedNodePaths t) (hd : ¬learnedPrefix v (learnedLeafAddress t i))
    (z w : ℝ) (hz : |z|≤1) (hw : |w|≤1) (hzw : z<w) :
    0<treeSignContrast (treeIntervenedMean t rho i x v w)-
      treeSignContrast (treeIntervenedMean t rho i x v z) := by
  have hρ : 0<rho∧rho<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  have h0 : |(0:ℝ)|≤rho:=by simpa using hr.1.le
  let o:=learnedPrefixObservation t i.val x
  have H:=learned_down_override_strict t rho 0 z w hρ h0 hz hw hzw o
    (learnedLeafAddress t i) v (learned_leaf_address_in t i) hv hd
  have hz':|treeIntervenedMean t rho i x v z|<1:=
    (learned_down_override_range t rho 0 z ⟨hr.1.le,hρ.2⟩ h0 hz o
      (learnedLeafAddress t i) v).trans_lt hρ.2
  have hw':|treeIntervenedMean t rho i x v w|<1:=
    (learned_down_override_range t rho 0 w ⟨hr.1.le,hρ.2⟩ h0 hw o
      (learnedLeafAddress t i) v).trans_lt hρ.2
  exact sub_pos.mpr (tree_sign_contrast_strict _ _ hz' hw' H)

end

end LTIntRelease.LTInt.P05

