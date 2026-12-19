/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeMessageProgram

namespace LTIntRelease.LTInt.P05

open Finset

noncomputable section

def learnedNodePaths : LearnedTree→List (List Bool)
  | .leaf=>[[]]
  | .fork l r=>[]::((learnedNodePaths l).map (List.cons false)++
      (learnedNodePaths r).map (List.cons true))

def learnedUpOverride {m : ℕ} (rho : ℝ) :
    LearnedTree→(List Bool→Option (LearnedToken m))→List Bool→ℝ→ℝ
  | _,_,[],z=>z
  | .leaf,obs,_::_,_=>learnedObservedSign (obs [])
  | .fork l r,obs,false::p,z=>treePhi rho
      (learnedUpOverride rho l (fun q=>obs (false::q)) p z)
      (learnedUp rho r (fun q=>obs (true::q)))
  | .fork l r,obs,true::p,z=>treePhi rho
      (learnedUp rho l (fun q=>obs (false::q)))
      (learnedUpOverride rho r (fun q=>obs (true::q)) p z)

theorem learned_up_override_range (t : LearnedTree) {m : ℕ} (rho z : ℝ)
    (hr : 0≤rho ∧ rho<1) (hz : |z|≤1)
    (obs : List Bool→Option (LearnedToken m)) (p : List Bool) :
    |learnedUpOverride rho t obs p z|≤1 := by
  induction t generalizing obs p with
  | leaf=>
    cases p with
    | nil=>exact hz
    | cons b p=>exact learned_up_range .leaf rho hr obs
  | fork l r ihl ihr=>
    cases p with
    | nil=>exact hz
    | cons b p=>
      cases b
      · exact tree_phi_range rho _ _ hr (ihl _ _) (learned_up_range r rho hr _)
      · exact tree_phi_range rho _ _ hr (learned_up_range l rho hr _) (ihr _ _)

theorem learned_up_override_strict (t : LearnedTree) {m : ℕ} (rho z z' : ℝ)
    (hr : 0<rho ∧ rho<1) (hz : |z|≤1) (hz' : |z'|≤1) (hlt : z<z')
    (obs : List Bool→Option (LearnedToken m)) (p : List Bool)
    (hp : p∈learnedNodePaths t) :
    learnedUpOverride rho t obs p z<learnedUpOverride rho t obs p z' := by
  induction t generalizing obs p with
  | leaf=>
    have h : p=[] := by simpa [learnedNodePaths] using hp
    subst p
    exact hlt
  | fork l r ihl ihr=>
    cases p with
    | nil=>exact hlt
    | cons b p=>
      cases b
      · have h : p∈learnedNodePaths l := by simpa [learnedNodePaths] using hp
        exact tree_phi_strict_left rho _ _ _ hr
          (learned_up_override_range l rho z ⟨hr.1.le,hr.2⟩ hz _ _)
          (learned_up_override_range l rho z' ⟨hr.1.le,hr.2⟩ hz' _ _)
          (learned_up_range r rho ⟨hr.1.le,hr.2⟩ _) (ihl _ _ h)
      · have h : p∈learnedNodePaths r := by simpa [learnedNodePaths] using hp
        exact tree_phi_strict_right rho _ _ _ hr
          (learned_up_range l rho ⟨hr.1.le,hr.2⟩ _)
          (learned_up_override_range r rho z ⟨hr.1.le,hr.2⟩ hz _ _)
          (learned_up_override_range r rho z' ⟨hr.1.le,hr.2⟩ hz' _ _) (ihr _ _ h)

-- Only an upward message outside the target path may be overridden.
-- At the first divergence, use the actual sibling reader.

def learnedDownOverride {m : ℕ} (rho : ℝ) :
    LearnedTree→(List Bool→Option (LearnedToken m))→List Bool→List Bool→ℝ→ℝ→ℝ
  | .fork l r,obs,false::p,false::v,u,z=>
      learnedDownOverride rho l (fun q=>obs (false::q)) p v
        (treePsi rho u (learnedUp rho r (fun q=>obs (true::q)))) z
  | .fork l r,obs,true::p,true::v,u,z=>
      learnedDownOverride rho r (fun q=>obs (true::q)) p v
        (treePsi rho u (learnedUp rho l (fun q=>obs (false::q)))) z
  | .fork l r,obs,false::p,true::v,u,z=>
      learnedDown rho l (fun q=>obs (false::q)) p
        (treePsi rho u (learnedUpOverride rho r (fun q=>obs (true::q)) v z))
  | .fork l r,obs,true::p,false::v,u,z=>
      learnedDown rho r (fun q=>obs (true::q)) p
        (treePsi rho u (learnedUpOverride rho l (fun q=>obs (false::q)) v z))
  | t,obs,p,_,u,_=>learnedDown rho t obs p u

theorem learned_down_override_strict (t : LearnedTree) {m : ℕ}
    (rho u z z' : ℝ) (hr : 0<rho ∧ rho<1) (hu : |u|≤rho)
    (hz : |z|≤1) (hz' : |z'|≤1) (hlt : z<z')
    (obs : List Bool→Option (LearnedToken m)) (p v : List Bool)
    (hp : p∈learnedLeafPaths t) (hv : v∈learnedNodePaths t)
    (hdis : ¬learnedPrefix v p) :
    learnedDownOverride rho t obs p v u z<
      learnedDownOverride rho t obs p v u z' := by
  induction t generalizing obs p v u with
  | leaf=>
    have hv' : v=[] := by simpa [learnedNodePaths] using hv
    subst v
    exact (hdis trivial).elim
  | fork l r ihl ihr=>
    cases p with
    | nil=>simp [learnedLeafPaths] at hp
    | cons b p=>
      cases v with
      | nil=>exact (hdis trivial).elim
      | cons a v=>
        cases b <;> cases a
        · have hp' : p∈learnedLeafPaths l := by simpa [learnedLeafPaths] using hp
          have hv' : v∈learnedNodePaths l := by simpa [learnedNodePaths] using hv
          have hu' := tree_psi_range rho u _ ⟨hr.1.le,hr.2⟩ hu
            (learned_up_range r rho ⟨hr.1.le,hr.2⟩ (fun q=>obs (true::q)))
          exact ihl _ hu' _ _ _ hp' hv' (fun h=>hdis ⟨rfl,h⟩)
        · have hv' : v∈learnedNodePaths r := by simpa [learnedNodePaths] using hv
          have h1 := learned_up_override_range r rho z ⟨hr.1.le,hr.2⟩ hz (fun q=>obs (true::q)) v
          have h2 := learned_up_override_range r rho z' ⟨hr.1.le,hr.2⟩ hz' (fun q=>obs (true::q)) v
          have h3 := learned_up_override_strict r rho z z' hr hz hz' hlt
            (fun q=>obs (true::q)) v hv'
          exact learned_down_external_strict l rho _ _ hr
            (tree_psi_range rho u _ ⟨hr.1.le,hr.2⟩ hu h1)
            (tree_psi_range rho u _ ⟨hr.1.le,hr.2⟩ hu h2)
            (tree_psi_strict_sibling rho u _ _ hr hu h1 h2 h3) _ _
        · have hv' : v∈learnedNodePaths l := by simpa [learnedNodePaths] using hv
          have h1 := learned_up_override_range l rho z ⟨hr.1.le,hr.2⟩ hz (fun q=>obs (false::q)) v
          have h2 := learned_up_override_range l rho z' ⟨hr.1.le,hr.2⟩ hz' (fun q=>obs (false::q)) v
          have h3 := learned_up_override_strict l rho z z' hr hz hz' hlt
            (fun q=>obs (false::q)) v hv'
          exact learned_down_external_strict r rho _ _ hr
            (tree_psi_range rho u _ ⟨hr.1.le,hr.2⟩ hu h1)
            (tree_psi_range rho u _ ⟨hr.1.le,hr.2⟩ hu h2)
            (tree_psi_strict_sibling rho u _ _ hr hu h1 h2 h3) _ _
        · have hp' : p∈learnedLeafPaths r := by simpa [learnedLeafPaths] using hp
          have hv' : v∈learnedNodePaths r := by simpa [learnedNodePaths] using hv
          have hu' := tree_psi_range rho u _ ⟨hr.1.le,hr.2⟩ hu
            (learned_up_range l rho ⟨hr.1.le,hr.2⟩ (fun q=>obs (false::q)))
          exact ihr _ hu' _ _ _ hp' hv' (fun h=>hdis ⟨rfl,h⟩)

theorem learned_up_all_sign (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (hr : 0<rho ∧ rho<1) (obs : List Bool→Option (LearnedToken m)) (b : Bool)
    (h : ∀ p∈learnedLeafPaths t,∃ x,obs p=some x ∧ x.1=b) :
    0<bitSign b*learnedUp rho t obs := by
  induction t generalizing obs with
  | leaf=>
    obtain ⟨x,hx,hb⟩:=h [] (by simp [learnedLeafPaths])
    simp [learnedUp,learnedObservedSign,hx,hb,tree_sign_square]
  | fork l r ihl ihr=>
    have hL := ihl (fun q=>obs (false::q)) (fun q hq=>h _ (by simp [learnedLeafPaths,hq]))
    have hR := ihr (fun q=>obs (true::q)) (fun q hq=>h _ (by simp [learnedLeafPaths,hq]))
    let a := learnedUp rho l (fun q=>obs (false::q))
    let b' := learnedUp rho r (fun q=>obs (true::q))
    have ha := learned_up_range l rho ⟨hr.1.le,hr.2⟩ (fun q=>obs (false::q))
    have hb' := learned_up_range r rho ⟨hr.1.le,hr.2⟩ (fun q=>obs (true::q))
    have hd := tree_combine_denom_pos (rho*a) (rho*b')
      (by rw [abs_mul,abs_of_pos hr.1]; exact (mul_le_of_le_one_right hr.1.le ha).trans_lt hr.2)
      (by rw [abs_mul,abs_of_pos hr.1]; exact (mul_le_of_le_one_right hr.1.le hb').trans hr.2.le)
    change 0<bitSign b*treePhi rho a b'
    unfold treePhi binaryCombine
    rw [← mul_div_assoc]
    apply div_pos _ hd
    change 0<bitSign b*a at hL
    change 0<bitSign b*b' at hR
    nlinarith [mul_pos hr.1 (add_pos hL hR)]

end

end LTIntRelease.LTInt.P05

