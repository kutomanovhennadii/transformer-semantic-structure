/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeTaggedUp

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

-- Once the chosen sibling has been encountered, its marked
-- occurrences remain in the downward argument at every later read.

def treeTagDownPlain {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) :
    LearnedTree→(List Bool→TreeArithmetic A)→List Bool→TreeTagged A→TreeTagged A
  | .leaf,_,_,u=>u
  | .fork l t,o,false::p,u=>treeTagDownPlain R hR r l (fun q=>o (false::q)) p
      (treeTagPsi R hR (.plain r) u (.plain (tree_arith_up R hR r t (fun q=>o (true::q)))))
  | .fork l t,o,true::p,u=>treeTagDownPlain R hR r t (fun q=>o (true::q)) p
      (treeTagPsi R hR (.plain r) u (.plain (tree_arith_up R hR r l (fun q=>o (false::q)))))
  | .fork _ _,_,[],u=>u

theorem tree_tag_down_plain_erase {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (p : List Bool) (u : TreeTagged A) :
    (treeTagDownPlain R hR r t o p u).expr=tree_arith_down R hR r t o p u.expr := by
  induction t generalizing o p u with
  | leaf=>rfl
  | fork l t ihl iht=>
    cases p with
    | nil=>rfl
    | cons b p=>cases b <;> simp [treeTagDownPlain,tree_tag_psi_erase,
        tree_arith_down,TreeTagged.plain,ihl,iht]

theorem tree_tag_down_plain_valid {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (p : List Bool) (u : TreeTagged A) (hu : u.Valid) :
    (treeTagDownPlain R hR r t o p u).Valid := by
  induction t generalizing o p u with
  | leaf=>exact hu
  | fork l t ihl iht=>
    cases p with
    | nil=>exact hu
    | cons b p=>
      cases b
      · exact ihl _ _ _ (tree_tag_psi_valid _ _ _ _ _ (tree_tag_plain_valid _) hu (tree_tag_plain_valid _))
      · exact iht _ _ _ (tree_tag_psi_valid _ _ _ _ _ (tree_tag_plain_valid _) hu (tree_tag_plain_valid _))

theorem tree_tag_down_plain_eval {A : Type} {m : ℕ} (f : A→ℝ)
    (R z : ℝ) (hR : 0≤R∧R<1) (r : TreeArithmetic A)
    (hr : 0≤r.eval f∧r.eval f≤R)
    (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (obs : List Bool→Option (LearnedToken m))
    (ho : ∀ q,(o q).eval f=learnedObservedSign (obs q))
    (p : List Bool) (u : TreeTagged A) (hu : |u.eval f z|≤r.eval f) :
    (treeTagDownPlain R hR r t o p u).eval f z=
      learnedDown (r.eval f) t obs p (u.eval f z) := by
  have hρ:0≤r.eval f∧r.eval f<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  induction t generalizing o obs p u with
  | leaf=>rfl
  | fork l t ihl iht=>
    cases p with
    | nil=>rfl
    | cons b p=>
      cases b
      · have H:=tree_arith_up_exact f R hR r hr t (fun q=>o (true::q))
          (fun q=>obs (true::q)) (fun q=>ho _)
        have Hr:=learned_up_range t (r.eval f) hρ (fun q=>obs (true::q))
        let U:=treeTagPsi R hR (TreeTagged.plain r) u
          (TreeTagged.plain (tree_arith_up R hR r t (fun q=>o (true::q))))
        have He:U.eval f z=treePsi (r.eval f) (u.eval f z) (learnedUp (r.eval f) t (fun q=>obs (true::q))) := by
          unfold U
          rw [tree_tag_psi_eval f z R hR _ _ _ (by simpa [tree_tag_plain_eval] using hr)
            (by simpa [tree_tag_plain_eval] using hu) (by rw [tree_tag_plain_eval,H];exact Hr)]
          rw [tree_tag_plain_eval,tree_tag_plain_eval,H]
        have HUr : |U.eval f z|≤r.eval f := by rw [He];exact tree_psi_range _ _ _ hρ hu Hr
        change (treeTagDownPlain R hR r l (fun q=>o (false::q)) p U).eval f z=_
        rw [ihl _ _ (fun q=>ho _) _ U HUr,He]
        rfl
      · have H:=tree_arith_up_exact f R hR r hr l (fun q=>o (false::q))
          (fun q=>obs (false::q)) (fun q=>ho _)
        have Hr:=learned_up_range l (r.eval f) hρ (fun q=>obs (false::q))
        let U:=treeTagPsi R hR (TreeTagged.plain r) u
          (TreeTagged.plain (tree_arith_up R hR r l (fun q=>o (false::q))))
        have He:U.eval f z=treePsi (r.eval f) (u.eval f z) (learnedUp (r.eval f) l (fun q=>obs (false::q))) := by
          unfold U
          rw [tree_tag_psi_eval f z R hR _ _ _ (by simpa [tree_tag_plain_eval] using hr)
            (by simpa [tree_tag_plain_eval] using hu) (by rw [tree_tag_plain_eval,H];exact Hr)]
          rw [tree_tag_plain_eval,tree_tag_plain_eval,H]
        have HUr : |U.eval f z|≤r.eval f := by rw [He];exact tree_psi_range _ _ _ hρ hu Hr
        change (treeTagDownPlain R hR r t (fun q=>o (true::q)) p U).eval f z=_
        rw [iht _ _ (fun q=>ho _) _ U HUr,He]
        rfl

def treeTagDownAt {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) :
    LearnedTree→(List Bool→TreeArithmetic A)→List Bool→List Bool→TreeTagged A→TreeTagged A
  | .fork l t,o,false::p,false::v,u=>treeTagDownAt R hR r l (fun q=>o (false::q)) p v
      (treeTagPsi R hR (.plain r) u (.plain (tree_arith_up R hR r t (fun q=>o (true::q)))))
  | .fork l t,o,true::p,true::v,u=>treeTagDownAt R hR r t (fun q=>o (true::q)) p v
      (treeTagPsi R hR (.plain r) u (.plain (tree_arith_up R hR r l (fun q=>o (false::q)))))
  | .fork l t,o,false::p,true::v,u=>treeTagDownPlain R hR r l (fun q=>o (false::q)) p
      (treeTagPsi R hR (.plain r) u (treeTagUpAt R hR r t (fun q=>o (true::q)) v))
  | .fork l t,o,true::p,false::v,u=>treeTagDownPlain R hR r t (fun q=>o (true::q)) p
      (treeTagPsi R hR (.plain r) u (treeTagUpAt R hR r l (fun q=>o (false::q)) v))
  | t,o,p,_,u=>treeTagDownPlain R hR r t o p u

theorem tree_tag_down_erase {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (p v : List Bool) (u : TreeTagged A) :
    (treeTagDownAt R hR r t o p v u).expr=tree_arith_down R hR r t o p u.expr := by
  induction t generalizing o p v u with
  | leaf=>rfl
  | fork l t ihl iht=>
    cases p with
    | nil=>rfl
    | cons b p=>
      cases v with
      | nil=>cases b <;> exact tree_tag_down_plain_erase R hR r (.fork l t) o _ u
      | cons a v=>cases b <;> cases a <;>
          simp [treeTagDownAt,tree_tag_down_plain_erase,tree_tag_psi_erase,
            tree_tag_up_erase,TreeTagged.plain,tree_arith_down,ihl,iht]

theorem tree_tag_down_valid {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (p v : List Bool) (u : TreeTagged A) (hu : u.Valid) :
    (treeTagDownAt R hR r t o p v u).Valid := by
  induction t generalizing o p v u with
  | leaf=>exact hu
  | fork l t ihl iht=>
    cases p with
    | nil=>exact hu
    | cons b p=>
      cases v with
      | nil=>cases b <;> exact tree_tag_down_plain_valid R hR r (.fork l t) o _ u hu
      | cons a v=>
        cases b <;> cases a
        · exact ihl _ _ _ _ (tree_tag_psi_valid _ _ _ _ _ (tree_tag_plain_valid _) hu (tree_tag_plain_valid _))
        · exact tree_tag_down_plain_valid _ _ _ _ _ _ _ (tree_tag_psi_valid _ _ _ _ _
            (tree_tag_plain_valid _) hu (tree_tag_up_valid _ _ _ _ _ _))
        · exact tree_tag_down_plain_valid _ _ _ _ _ _ _ (tree_tag_psi_valid _ _ _ _ _
            (tree_tag_plain_valid _) hu (tree_tag_up_valid _ _ _ _ _ _))
        · exact iht _ _ _ _ (tree_tag_psi_valid _ _ _ _ _ (tree_tag_plain_valid _) hu (tree_tag_plain_valid _))

theorem tree_tag_down_eval {A : Type} {m : ℕ} (f : A→ℝ)
    (R z : ℝ) (hR : 0≤R∧R<1) (hz : |z|≤1)
    (r : TreeArithmetic A) (hr : 0≤r.eval f∧r.eval f≤R)
    (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (obs : List Bool→Option (LearnedToken m))
    (ho : ∀ q,(o q).eval f=learnedObservedSign (obs q))
    (p v : List Bool) (u : TreeTagged A) (hu : |u.eval f z|≤r.eval f) :
    (treeTagDownAt R hR r t o p v u).eval f z=
      learnedDownOverride (r.eval f) t obs p v (u.eval f z) z := by
  have hρ:0≤r.eval f∧r.eval f<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  induction t generalizing o obs p v u with
  | leaf=>rfl
  | fork l t ihl iht=>
    cases p with
    | nil=>rfl
    | cons b p=>
      cases v with
      | nil=>cases b <;> exact tree_tag_down_plain_eval f R z hR r hr (.fork l t) o obs ho _ u hu
      | cons a v=>
        cases b <;> cases a
        · let a := TreeTagged.plain (tree_arith_up R hR r t (fun q=>o (true::q)))
          have HA:a.eval f z=learnedUp (r.eval f) t (fun q=>obs (true::q)) := by rw [tree_tag_plain_eval];exact tree_arith_up_exact f R hR r hr t _ _ (fun q=>ho _)
          have Ha:|a.eval f z|≤1 := by rw [HA]; exact learned_up_range t (r.eval f) hρ _
          let U:=treeTagPsi R hR (TreeTagged.plain r) u a
          have HU:U.eval f z=treePsi (r.eval f) (u.eval f z) (a.eval f z) := by
            unfold U
            rw [tree_tag_psi_eval f z R hR _ _ _ (by simpa [tree_tag_plain_eval] using hr)
              (by simpa [tree_tag_plain_eval] using hu) Ha,tree_tag_plain_eval]
          have HUr:|U.eval f z|≤r.eval f := by rw [HU];exact tree_psi_range _ _ _ hρ hu Ha
          change (treeTagDownAt R hR r l (fun q=>o (false::q)) p v U).eval f z=_
          rw [ihl _ _ (fun q=>ho _) p v U HUr,HU,HA]
          rfl
        · let a := treeTagUpAt R hR r t (fun q=>o (true::q)) v
          have HA:a.eval f z=learnedUpOverride (r.eval f) t (fun q=>obs (true::q)) v z := tree_tag_up_eval f R z hR hz r hr t _ _ (fun q=>ho _) v
          have Ha:|a.eval f z|≤1 := by rw [HA]; exact learned_up_override_range t (r.eval f) z hρ hz _ v
          let U:=treeTagPsi R hR (TreeTagged.plain r) u a
          have HU:U.eval f z=treePsi (r.eval f) (u.eval f z) (a.eval f z) := by
            unfold U
            rw [tree_tag_psi_eval f z R hR _ _ _ (by simpa [tree_tag_plain_eval] using hr)
              (by simpa [tree_tag_plain_eval] using hu) Ha,tree_tag_plain_eval]
          have HUr:|U.eval f z|≤r.eval f := by rw [HU];exact tree_psi_range _ _ _ hρ hu Ha
          change (treeTagDownPlain R hR r l (fun q=>o (false::q)) p U).eval f z=_
          rw [tree_tag_down_plain_eval f R z hR r hr l _ _ (fun q=>ho _) p U HUr,HU,HA]
          rfl
        · let a := treeTagUpAt R hR r l (fun q=>o (false::q)) v
          have HA:a.eval f z=learnedUpOverride (r.eval f) l (fun q=>obs (false::q)) v z := tree_tag_up_eval f R z hR hz r hr l _ _ (fun q=>ho _) v
          have Ha:|a.eval f z|≤1 := by rw [HA]; exact learned_up_override_range l (r.eval f) z hρ hz _ v
          let U:=treeTagPsi R hR (TreeTagged.plain r) u a
          have HU:U.eval f z=treePsi (r.eval f) (u.eval f z) (a.eval f z) := by
            unfold U
            rw [tree_tag_psi_eval f z R hR _ _ _ (by simpa [tree_tag_plain_eval] using hr)
              (by simpa [tree_tag_plain_eval] using hu) Ha,tree_tag_plain_eval]
          have HUr:|U.eval f z|≤r.eval f := by rw [HU];exact tree_psi_range _ _ _ hρ hu Ha
          change (treeTagDownPlain R hR r t (fun q=>o (true::q)) p U).eval f z=_
          rw [tree_tag_down_plain_eval f R z hR r hr t _ _ (fun q=>ho _) p U HUr,HU,HA]
          rfl
        · let a := TreeTagged.plain (tree_arith_up R hR r l (fun q=>o (false::q)))
          have HA:a.eval f z=learnedUp (r.eval f) l (fun q=>obs (false::q)) := by rw [tree_tag_plain_eval];exact tree_arith_up_exact f R hR r hr l _ _ (fun q=>ho _)
          have Ha:|a.eval f z|≤1 := by rw [HA]; exact learned_up_range l (r.eval f) hρ _
          let U:=treeTagPsi R hR (TreeTagged.plain r) u a
          have HU:U.eval f z=treePsi (r.eval f) (u.eval f z) (a.eval f z) := by
            unfold U
            rw [tree_tag_psi_eval f z R hR _ _ _ (by simpa [tree_tag_plain_eval] using hr)
              (by simpa [tree_tag_plain_eval] using hu) Ha,tree_tag_plain_eval]
          have HUr:|U.eval f z|≤r.eval f := by rw [HU];exact tree_psi_range _ _ _ hρ hu Ha
          change (treeTagDownAt R hR r t (fun q=>o (true::q)) p v U).eval f z=_
          rw [iht _ _ (fun q=>ho _) p v U HUr,HU,HA]
          rfl

theorem learned_down_override_range {m : ℕ} (t : LearnedTree) (rho u z : ℝ)
    (hr : 0≤rho∧rho<1) (hu : |u|≤rho) (hz : |z|≤1)
    (obs : List Bool→Option (LearnedToken m)) (p v : List Bool) :
    |learnedDownOverride rho t obs p v u z|≤rho := by
  induction t generalizing u obs p v with
  | leaf=>exact hu
  | fork l t ihl iht=>
    cases p with
    | nil=>exact hu
    | cons b p=>
      cases v with
      | nil=>cases b <;> exact learned_down_range (.fork l t) rho u hr hu obs _
      | cons a v=>
        cases b <;> cases a
        · exact ihl _ (tree_psi_range _ _ _ hr hu (learned_up_range t rho hr _)) _ _ _
        · exact learned_down_range l rho _ hr
            (tree_psi_range _ _ _ hr hu (learned_up_override_range t rho z hr hz _ v)) _ _
        · exact learned_down_range t rho _ hr
            (tree_psi_range _ _ _ hr hu (learned_up_override_range l rho z hr hz _ v)) _ _
        · exact iht _ (tree_psi_range _ _ _ hr hu (learned_up_range l rho hr _)) _ _ _

end

end LTIntRelease.LTInt.P05

