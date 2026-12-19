/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeActualReadPath

namespace LTIntRelease.LTInt.P05

noncomputable section

def learnedNodeMessage {m : ℕ} (rho : ℝ) :
    LearnedTree→(List Bool→Option (LearnedToken m))→List Bool→ℝ
  | t,obs,[]=>learnedUp rho t obs
  | .fork l _,obs,false::p=>learnedNodeMessage rho l (fun q=>obs (false::q)) p
  | .fork _ r,obs,true::p=>learnedNodeMessage rho r (fun q=>obs (true::q)) p
  | .leaf,obs,_:: _=>learnedUp rho .leaf obs

theorem learned_up_obs_congr (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (o o' : List Bool→Option (LearnedToken m))
    (h : ∀ p∈learnedLeafPaths t,o p=o' p) :
    learnedUp rho t o=learnedUp rho t o' := by
  induction t generalizing o o' with
  | leaf=>simp [learnedUp,h [] (by simp [learnedLeafPaths])]
  | fork l r ihl ihr=>
    rw [learnedUp,learnedUp,ihl _ _ (fun p hp=>h _ (by simp [learnedLeafPaths,hp])),
      ihr _ _ (fun p hp=>h _ (by simp [learnedLeafPaths,hp]))]

theorem learned_down_obs_congr (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (o o' : List Bool→Option (LearnedToken m)) (p : List Bool) (u : ℝ)
    (h : ∀ q∈learnedLeafPaths t,o q=o' q) :
    learnedDown rho t o p u=learnedDown rho t o' p u := by
  induction t generalizing o o' p u with
  | leaf=>rfl
  | fork l r ihl ihr=>
    have hl : ∀ q∈learnedLeafPaths l,o (false::q)=o' (false::q) :=
      fun q hq=>h _ (by simp [learnedLeafPaths,hq])
    have hr : ∀ q∈learnedLeafPaths r,o (true::q)=o' (true::q) :=
      fun q hq=>h _ (by simp [learnedLeafPaths,hq])
    cases p with
    | nil=>rfl
    | cons b p=>
      cases b
      · rw [learnedDown,learnedDown,learned_up_obs_congr r rho _ _ hr]
        exact ihl _ _ _ _ hl
      · rw [learnedDown,learnedDown,learned_up_obs_congr l rho _ _ hl]
        exact ihr _ _ _ _ hr

theorem learned_up_override_restore (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (o : List Bool→Option (LearnedToken m)) (v : List Bool) :
    learnedUpOverride rho t o v (learnedNodeMessage rho t o v)=learnedUp rho t o := by
  induction t generalizing o v with
  | leaf=>cases v <;> rfl
  | fork l r ihl ihr=>
    cases v with
    | nil=>rfl
    | cons b v=>
      cases b
      · rw [learnedUpOverride,learnedNodeMessage,ihl,learnedUp]
      · rw [learnedUpOverride,learnedNodeMessage,ihr,learnedUp]

theorem learned_down_override_restore (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (o : List Bool→Option (LearnedToken m)) (p v : List Bool) (u : ℝ) :
    learnedDownOverride rho t o p v u (learnedNodeMessage rho t o v)=learnedDown rho t o p u := by
  induction t generalizing o p v u with
  | leaf=>rfl
  | fork l r ihl ihr=>
    cases p with
    | nil=>rfl
    | cons b p=>
      cases v with
      | nil=>cases b <;> rfl
      | cons a v=>
        cases b <;> cases a
        · rw [learnedDownOverride,learnedNodeMessage,ihl,learnedDown]
        · rw [learnedDownOverride,learnedNodeMessage,learned_up_override_restore,learnedDown]
        · rw [learnedDownOverride,learnedNodeMessage,learned_up_override_restore,learnedDown]
        · rw [learnedDownOverride,learnedNodeMessage,ihr,learnedDown]

theorem learned_up_override_outside (t : LearnedTree) {m : ℕ} (rho z : ℝ)
    (o o' : List Bool→Option (LearnedToken m)) (v : List Bool)
    (hv : v∈learnedNodePaths t)
    (h : ∀ q∈learnedLeafPaths t,¬learnedPrefix v q→ o q=o' q) :
    learnedUpOverride rho t o v z=learnedUpOverride rho t o' v z := by
  induction t generalizing o o' v with
  | leaf=>
    have hv' : v=[] := by simpa [learnedNodePaths] using hv
    subst v
    rfl
  | fork l r ihl ihr=>
    cases v with
    | nil=>rfl
    | cons b v=>
      cases b
      · rw [learnedUpOverride,learnedUpOverride]
        congr 1
        · apply ihl _ _ _ (by simpa [learnedNodePaths] using hv)
          intro q hq hn
          exact h _ (by simp [learnedLeafPaths,hq]) (fun H=>hn H.2)
        · apply learned_up_obs_congr
          intro q hq
          exact h _ (by simp [learnedLeafPaths,hq]) (fun H=>Bool.false_ne_true H.1)
      · rw [learnedUpOverride,learnedUpOverride]
        congr 1
        · apply learned_up_obs_congr
          intro q hq
          exact h _ (by simp [learnedLeafPaths,hq]) (fun H=>(Ne.symm Bool.false_ne_true) H.1)
        · apply ihr _ _ _ (by simpa [learnedNodePaths] using hv)
          intro q hq hn
          exact h _ (by simp [learnedLeafPaths,hq]) (fun H=>hn H.2)

theorem learned_down_override_outside (t : LearnedTree) {m : ℕ} (rho u z : ℝ)
    (o o' : List Bool→Option (LearnedToken m)) (p v : List Bool)
    (hp : p∈learnedLeafPaths t) (hv : v∈learnedNodePaths t)
    (hd : ¬learnedPrefix v p)
    (h : ∀ q∈learnedLeafPaths t,¬learnedPrefix v q→ o q=o' q) :
    learnedDownOverride rho t o p v u z=learnedDownOverride rho t o' p v u z := by
  induction t generalizing o o' p v u with
  | leaf=>
    have hv' : v=[] := by simpa [learnedNodePaths] using hv
    subst v
    exact (hd trivial).elim
  | fork l r ihl ihr=>
    cases p with
    | nil=>simp [learnedLeafPaths] at hp
    | cons b p=>
      cases v with
      | nil=>exact (hd trivial).elim
      | cons a v=>
        cases b <;> cases a
        · have hl : ∀ q∈learnedLeafPaths l,¬learnedPrefix v q→ o (false::q)=o' (false::q) :=
            fun q hq hn=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>hn H.2)
          have hr : ∀ q∈learnedLeafPaths r,o (true::q)=o' (true::q) :=
            fun q hq=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>Bool.false_ne_true H.1)
          rw [learnedDownOverride,learnedDownOverride,learned_up_obs_congr r rho _ _ hr]
          exact ihl _ _ _ _ _ (by simpa [learnedLeafPaths] using hp)
            (by simpa [learnedNodePaths] using hv) (fun H=>hd ⟨rfl,H⟩) hl
        · have hl : ∀ q∈learnedLeafPaths l,o (false::q)=o' (false::q) :=
            fun q hq=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>(Ne.symm Bool.false_ne_true) H.1)
          have hr : ∀ q∈learnedLeafPaths r,¬learnedPrefix v q→ o (true::q)=o' (true::q) :=
            fun q hq hn=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>hn H.2)
          rw [learnedDownOverride,learnedDownOverride,
            learned_up_override_outside r rho z _ _ v (by simpa [learnedNodePaths] using hv) hr]
          exact learned_down_obs_congr l rho _ _ p _ hl
        · have hl : ∀ q∈learnedLeafPaths l,¬learnedPrefix v q→ o (false::q)=o' (false::q) :=
            fun q hq hn=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>hn H.2)
          have hr : ∀ q∈learnedLeafPaths r,o (true::q)=o' (true::q) :=
            fun q hq=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>Bool.false_ne_true H.1)
          rw [learnedDownOverride,learnedDownOverride,
            learned_up_override_outside l rho z _ _ v (by simpa [learnedNodePaths] using hv) hl]
          exact learned_down_obs_congr r rho _ _ p _ hr
        · have hl : ∀ q∈learnedLeafPaths l,o (false::q)=o' (false::q) :=
            fun q hq=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>(Ne.symm Bool.false_ne_true) H.1)
          have hr : ∀ q∈learnedLeafPaths r,¬learnedPrefix v q→ o (true::q)=o' (true::q) :=
            fun q hq hn=>h _ (by simp [learnedLeafPaths,hq]) (fun H=>hn H.2)
          rw [learnedDownOverride,learnedDownOverride,learned_up_obs_congr l rho _ _ hl]
          exact ihr _ _ _ _ _ (by simpa [learnedLeafPaths] using hp)
            (by simpa [learnedNodePaths] using hv) (fun H=>hd ⟨rfl,H⟩) hr

theorem learned_node_message_range (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (hr : 0≤rho ∧ rho<1) (o : List Bool→Option (LearnedToken m)) (v : List Bool) :
    |learnedNodeMessage rho t o v|≤1 := by
  induction t generalizing o v with
  | leaf=>cases v <;> exact learned_up_range .leaf rho hr o
  | fork l r ihl ihr=>
    cases v with
    | nil=>exact learned_up_range (.fork l r) rho hr o
    | cons b v=>
      cases b
      · exact ihl _ _
      · exact ihr _ _

theorem learned_node_message_all_sign (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (hr : 0<rho ∧ rho<1) (o : List Bool→Option (LearnedToken m)) (v : List Bool)
    (hv : v∈learnedNodePaths t) (b : Bool)
    (h : ∀ q∈learnedLeafPaths t,learnedPrefix v q→∃ x,o q=some x ∧ x.1=b) :
    0<bitSign b*learnedNodeMessage rho t o v := by
  induction t generalizing o v with
  | leaf=>
    have hv' : v=[] := by simpa [learnedNodePaths] using hv
    subst v
    exact learned_up_all_sign .leaf rho hr o b (fun q hq=>h q hq trivial)
  | fork l r ihl ihr=>
    cases v with
    | nil=>exact learned_up_all_sign (.fork l r) rho hr o b (fun q hq=>h q hq trivial)
    | cons a v=>
      cases a
      · apply ihl _ _ (by simpa [learnedNodePaths] using hv)
        intro q hq hpre
        exact h _ (by simp [learnedLeafPaths,hq]) ⟨rfl,hpre⟩
      · apply ihr _ _ (by simpa [learnedNodePaths] using hv)
        intro q hq hpre
        exact h _ (by simp [learnedLeafPaths,hq]) ⟨rfl,hpre⟩

theorem learned_natural_subtree_reaction (t : LearnedTree) {m : ℕ} (rho : ℝ)
    (hr : 0<rho ∧ rho<1) (o o' : List Bool→Option (LearnedToken m))
    (p v : List Bool) (hp : p∈learnedLeafPaths t) (hv : v∈learnedNodePaths t)
    (hd : ¬learnedPrefix v p)
    (h : ∀ q∈learnedLeafPaths t,¬learnedPrefix v q→ o q=o' q)
    (hneg : ∀ q∈learnedLeafPaths t,learnedPrefix v q→∃ x,o q=some x ∧ x.1=false)
    (hpos : ∀ q∈learnedLeafPaths t,learnedPrefix v q→∃ x,o' q=some x ∧ x.1=true) :
    learnedDown rho t o p 0<learnedDown rho t o' p 0 := by
  let z := learnedNodeMessage rho t o v
  let z' := learnedNodeMessage rho t o' v
  have hn := learned_node_message_all_sign t rho hr o v hv false hneg
  have hP := learned_node_message_all_sign t rho hr o' v hv true hpos
  have hlt : z<z' := by simp [bitSign,z,z'] at *; linarith
  have H := learned_down_override_strict t rho 0 z z' hr
    (by simpa using hr.1.le)
    (learned_node_message_range t rho ⟨hr.1.le,hr.2⟩ o v)
    (learned_node_message_range t rho ⟨hr.1.le,hr.2⟩ o' v)
    hlt o p v hp hv hd
  rw [show z=learnedNodeMessage rho t o v from rfl,learned_down_override_restore] at H
  rw [learned_down_override_outside t rho 0 z' o o' p v hp hv hd h,
    show z'=learnedNodeMessage rho t o' v from rfl,learned_down_override_restore] at H
  exact H

end

end LTIntRelease.LTInt.P05

