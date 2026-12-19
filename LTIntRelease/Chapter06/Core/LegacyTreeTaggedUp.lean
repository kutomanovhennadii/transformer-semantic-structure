/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeTaggedExpressions

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

-- Exactly the selected node's message is marked at each occurrence;
-- the underlying expression still computes that message normally.

def treeTagUpAt {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) :
    LearnedTree→(List Bool→TreeArithmetic A)→List Bool→TreeTagged A
  | t,o,[]=> (TreeTagged.plain (tree_arith_up R hR r t o)).root
  | .leaf,o,_::_=>.plain (o [])
  | .fork l t,o,false::v=>treeTagPhi R hR (.plain r)
      (treeTagUpAt R hR r l (fun q=>o (false::q)) v)
      (.plain (tree_arith_up R hR r t (fun q=>o (true::q))))
  | .fork l t,o,true::v=>treeTagPhi R hR (.plain r)
      (.plain (tree_arith_up R hR r l (fun q=>o (false::q))))
      (treeTagUpAt R hR r t (fun q=>o (true::q)) v)

theorem tree_tag_up_erase {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) (t : LearnedTree)
    (o : List Bool→TreeArithmetic A) (v : List Bool) :
    (treeTagUpAt R hR r t o v).expr=tree_arith_up R hR r t o := by
  induction t generalizing o v with
  | leaf=>cases v <;> rfl
  | fork l t ihl iht=>
    cases v with
    | nil=>rfl
    | cons b v=>cases b <;>
        simp [treeTagUpAt,tree_tag_phi_erase,TreeTagged.plain,tree_arith_up,ihl,iht]

theorem tree_tag_up_valid {A : Type} (R : ℝ) (hR : 0≤R∧R<1)
    (r : TreeArithmetic A) (t : LearnedTree)
    (o : List Bool→TreeArithmetic A) (v : List Bool) :
    (treeTagUpAt R hR r t o v).Valid := by
  induction t generalizing o v with
  | leaf=>
    cases v with
    | nil=>exact tree_tag_root_valid _ (tree_tag_plain_valid _)
    | cons b v=>exact tree_tag_plain_valid _
  | fork l t ihl iht=>
    cases v with
    | nil=>exact tree_tag_root_valid _ (tree_tag_plain_valid _)
    | cons b v=>
      cases b
      · exact tree_tag_phi_valid _ _ _ _ _ (tree_tag_plain_valid _)
          (ihl _ _) (tree_tag_plain_valid _)
      · exact tree_tag_phi_valid _ _ _ _ _ (tree_tag_plain_valid _)
          (tree_tag_plain_valid _) (iht _ _)

theorem tree_tag_up_eval {A : Type} {m : ℕ} (f : A→ℝ)
    (R z : ℝ) (hR : 0≤R∧R<1) (hz : |z|≤1)
    (r : TreeArithmetic A) (hr : 0≤r.eval f∧r.eval f≤R)
    (t : LearnedTree) (o : List Bool→TreeArithmetic A)
    (obs : List Bool→Option (LearnedToken m))
    (ho : ∀ p,(o p).eval f=learnedObservedSign (obs p)) (v : List Bool) :
    (treeTagUpAt R hR r t o v).eval f z=learnedUpOverride (r.eval f) t obs v z := by
  have hρ:0≤r.eval f∧r.eval f<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  induction t generalizing o obs v with
  | leaf=>
    cases v with
    | nil=>exact tree_tag_root_eval _ _ _
    | cons b v=>simpa [treeTagUpAt,learnedUpOverride,tree_tag_plain_eval] using ho []
  | fork l t ihl iht=>
    cases v with
    | nil=>exact tree_tag_root_eval _ _ _
    | cons b v=>
      cases b
      · have HL:=ihl (fun q=>o (false::q)) (fun q=>obs (false::q)) (fun q=>ho _) v
        have HT:=tree_arith_up_exact f R hR r hr t (fun q=>o (true::q))
          (fun q=>obs (true::q)) (fun q=>ho _)
        have HLr:=learned_up_override_range l (r.eval f) z hρ hz (fun q=>obs (false::q)) v
        have HTr:=learned_up_range t (r.eval f) hρ (fun q=>obs (true::q))
        rw [treeTagUpAt,tree_tag_phi_eval f z R hR _ _ _
          (by simpa [tree_tag_plain_eval] using hr) (by rw [HL];exact HLr)
          (by rw [tree_tag_plain_eval,HT];exact HTr),
          tree_tag_plain_eval,HL,tree_tag_plain_eval,HT]
        rfl
      · have HL:=tree_arith_up_exact f R hR r hr l (fun q=>o (false::q))
          (fun q=>obs (false::q)) (fun q=>ho _)
        have HT:=iht (fun q=>o (true::q)) (fun q=>obs (true::q)) (fun q=>ho _) v
        have HLr:=learned_up_range l (r.eval f) hρ (fun q=>obs (false::q))
        have HTr:=learned_up_override_range t (r.eval f) z hρ hz (fun q=>obs (true::q)) v
        rw [treeTagUpAt,tree_tag_phi_eval f z R hR _ _ _
          (by simpa [tree_tag_plain_eval] using hr) (by rw [tree_tag_plain_eval,HL];exact HLr)
          (by rw [HT];exact HTr),tree_tag_plain_eval,tree_tag_plain_eval,HL,HT]
        rfl

-- Every legitimate selected node has at least one marked occurrence.
-- The two rational copies of each tagged child are preserved by the
-- exact constructor union, so no selected occurrence is omitted.

end

end LTIntRelease.LTInt.P05

