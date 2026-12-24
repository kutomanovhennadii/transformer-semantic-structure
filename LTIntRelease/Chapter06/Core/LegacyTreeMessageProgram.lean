/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeOrderedPath

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def learnedObservedSign {m : ℕ} (o : Option (LearnedToken m)) : ℝ :=
  match o with
  | none=>0
  | some x=>bitSign x.1

def learnedUp {m : ℕ} (rho : ℝ) :
    LearnedTree→(List Bool→Option (LearnedToken m))→ℝ
  | .leaf,obs=>learnedObservedSign (obs [])
  | .fork l r,obs=>treePhi rho
      (learnedUp rho l (fun p=>obs (false::p)))
      (learnedUp rho r (fun p=>obs (true::p)))

theorem learned_up_exact (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1)
    (obs : List Bool→Option (LearnedToken m)) :
    learnedUp rho t obs=learnedLikelihoodMean (learnedLikelihood t m rho obs) := by
  induction t generalizing obs with
  | leaf=>
    unfold learnedUp learnedLikelihoodMean
    rw [learned_likelihood_leaf,learned_likelihood_leaf]
    have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    cases h : obs [] with
    | none=>simp [learnedObservedSign,h,learnedObsWeight]
    | some x=>
      rcases x with ⟨b,i⟩
      cases b <;> norm_num [learnedObservedSign,h,learnedObsWeight,bitSign,hm']
  | fork l r ihl ihr=>
    rw [learnedUp,ihl,ihr,learned_actual_upward_message l r m hm rho hr]

theorem learned_up_range (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (hr : 0≤rho ∧ rho<1) (obs : List Bool→Option (LearnedToken m)) :
    |learnedUp rho t obs|≤1 := by
  induction t generalizing obs with
  | leaf=>
    unfold learnedUp learnedObservedSign
    split
    · norm_num
    · rename_i x hx
      cases x.1 <;> norm_num [bitSign]
  | fork l r ihl ihr=>
    exact tree_phi_range rho _ _ hr (ihl _) (ihr _)

def learnedDown {m : ℕ} (rho : ℝ) :
    LearnedTree→(List Bool→Option (LearnedToken m))→List Bool→ℝ→ℝ
  | .leaf,_,_,u=>u
  | .fork l r,obs,false::p,u=>learnedDown rho l (fun q=>obs (false::q)) p
      (treePsi rho u (learnedUp rho r (fun q=>obs (true::q))))
  | .fork l r,obs,true::p,u=>learnedDown rho r (fun q=>obs (true::q)) p
      (treePsi rho u (learnedUp rho l (fun q=>obs (false::q))))
  | .fork _ _,_,[],u=>u

theorem learned_down_exact (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1) (obs : List Bool→Option (LearnedToken m))
    (p : List Bool) (u : ℝ) :
    learnedDown rho t obs p u=learnedPredictionMean m rho t obs p u := by
  induction t generalizing obs p u with
  | leaf=>rfl
  | fork l r ihl ihr=>
    cases p with
    | nil=>rfl
    | cons b p=>
      cases b
      · rw [learnedDown,learnedPredictionMean,learned_up_exact r m hm rho hr,ihl]
      · rw [learnedDown,learnedPredictionMean,learned_up_exact l m hm rho hr,ihr]

theorem learned_down_range (t : LearnedTree) {m : ℕ} (rho u : ℝ)
    (hr : 0≤rho ∧ rho<1) (hu : |u|≤rho)
    (obs : List Bool→Option (LearnedToken m)) (p : List Bool) :
    |learnedDown rho t obs p u|≤rho := by
  induction t generalizing obs p u with
  | leaf=>exact hu
  | fork l r ihl ihr=>
    cases p with
    | nil=>exact hu
    | cons b p=>
      cases b
      · exact ihl _ (tree_psi_range rho u _ hr hu (learned_up_range r rho hr _)) _ _
      · exact ihr _ (tree_psi_range rho u _ hr hu (learned_up_range l rho hr _)) _ _

theorem learned_down_external_strict (t : LearnedTree) {m : ℕ} (rho u v : ℝ)
    (hr : 0<rho ∧ rho<1) (hu : |u|≤rho) (hv : |v|≤rho) (huv : u<v)
    (obs : List Bool→Option (LearnedToken m)) (p : List Bool) :
    learnedDown rho t obs p u<learnedDown rho t obs p v := by
  induction t generalizing obs p u v with
  | leaf=>exact huv
  | fork l r ihl ihr=>
    cases p with
    | nil=>exact huv
    | cons b p=>
      cases b
      · let a := learnedUp rho r (fun q=>obs (true::q))
        have ha := learned_up_range r rho ⟨hr.1.le,hr.2⟩ (fun q=>obs (true::q))
        exact ihl _ _ (tree_psi_range rho u a ⟨hr.1.le,hr.2⟩ hu ha)
          (tree_psi_range rho v a ⟨hr.1.le,hr.2⟩ hv ha)
          (tree_psi_strict_external rho u v a hr hu hv ha huv) _ _
      · let a := learnedUp rho l (fun q=>obs (false::q))
        have ha := learned_up_range l rho ⟨hr.1.le,hr.2⟩ (fun q=>obs (false::q))
        exact ihr _ _ (tree_psi_range rho u a ⟨hr.1.le,hr.2⟩ hu ha)
          (tree_psi_range rho v a ⟨hr.1.le,hr.2⟩ hv ha)
          (tree_psi_strict_external rho u v a hr hu hv ha huv) _ _

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem learned_operational_causal_law (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1) (j : Fin (learnedLeafCount t))
    (x : LearnedText t m) (a : LearnedToken m) :
    learnedPrefixJoint t m rho j x a/learnedPrefixMass t m rho j.val x=
      treeTokenProb m (learnedDown rho t
        (learnedPrefixObservation t j.val x) (learnedLeafAddress t j) 0) a := by
  rw [learned_causal_prediction_exact t m hm rho hr,learned_down_exact t m hm rho hr]
  rfl

end

end LTIntRelease.LTInt.P05

