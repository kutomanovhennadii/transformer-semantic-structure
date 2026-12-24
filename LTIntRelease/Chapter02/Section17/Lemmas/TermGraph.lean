/- Chapter 2, Section 2.17: the term graph of a text of the language of Definition 235, used in the
realization of Definition 211. The term graph of a text is the parse tree of its term restricted to the
subterms with a defined value: the vertices are the occurrences of subterms with a defined value, the
occurrence of `f(t₁, …, t_m)` with a defined value is formed by `f` from the occurrences of the arguments
(their values are defined, because the totalization is strict), and the occurrence of a name is not
formed. Its finiteness and acyclicity follow from the finiteness of the term. -/
import LTIntRelease.Chapter02.Section17.Lemmas.Terms
import LTIntRelease.Chapter02.Section15.Lemmas

namespace LTIntRelease.LTInt.Ch2
open P01R Finset
noncomputable section

section TermGraphText
variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)

/-- The parse tree of a term as a plain tree: a name `n_a` or a constructor `f` with the trees of its
arguments (the string of the term is forgotten). -/
inductive PTree : Q → Type
  | name (q : Q) (a : C q) : PTree q
  | op (q : Q) (f : S.Op q) (ds : ∀ i : Fin (S.arity f), PTree (S.arg f i)) : PTree q

/-- The occurrences of the subterms of a parse tree `d`: the root of `d` and the occurrences inside the
`i`-th argument. -/
inductive POcc : {q : Q} → PTree S q → Q → Type
  | root {q : Q} (d : PTree S q) : POcc d q
  | sub {q : Q} {f : S.Op q} {ds : ∀ i : Fin (S.arity f), PTree S (S.arg f i)}
      (i : Fin (S.arity f)) {q' : Q} (w : POcc (ds i) q') : POcc (PTree.op q f ds) q'

variable {S}

/-- The value of a parse tree under the strict totalization. -/
def PTree.val : {q : Q} → PTree S q → Option (C q)
  | _, .name _ a => some a
  | _, .op _ f ds => strictRun S f (fun i => PTree.val (ds i))

/-- The number of nodes of a parse tree. -/
def PTree.size : {q : Q} → PTree S q → ℕ
  | _, .name _ _ => 1
  | _, .op _ _ ds => 1 + ∑ i, PTree.size (ds i)

theorem PTree.size_lt {q : Q} {f : S.Op q} (ds : ∀ i, PTree S (S.arg f i)) (i : Fin (S.arity f)) :
    (ds i).size < (PTree.op q f ds).size := by
  have h : (ds i).size ≤ ∑ j, (ds j).size :=
    Finset.single_le_sum (f := fun j => (ds j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [PTree.size]
  omega

/-- The plain parse tree of a typed derivation. -/
def TD.toPTree : {q : Q} → {t : List (TSym S)} → TD S q t → PTree S q
  | _, _, .name q a => .name q a
  | _, _, .op q f _ ds => .op q f (fun i => TD.toPTree (ds i))

theorem TD.val_toPTree {q : Q} {t : List (TSym S)} (d : TD S q t) :
    PTree.val (TD.toPTree d) = TD.val S d := by
  induction d with
  | name q a => rfl
  | op q f ts ds ih => simp only [TD.toPTree, PTree.val, TD.val, ih]

/-- The value of the subterm at an occurrence. -/
def POcc.val : ∀ {q : Q} {d : PTree S q} {q' : Q}, POcc S d q' → Option (C q')
  | _, _, _, .root d => d.val
  | _, _, _, .sub _ w => POcc.val w

/-- The size of the subtree at an occurrence. -/
def POcc.height : ∀ {q : Q} {d : PTree S q} {q' : Q}, POcc S d q' → ℕ
  | _, _, _, .root d => d.size
  | _, _, _, .sub _ w => POcc.height w

/-- The formation of an occurrence: the root of `op q f ds` is formed by `f` from the roots of the
arguments, the root of a name is not formed, an occurrence inside an argument is formed as in it. -/
def POcc.form : ∀ {q : Q} {d : PTree S q} {q' : Q}, POcc S d q' →
    Option (Σ g : S.Op q', ∀ j, POcc S d (S.arg g j))
  | _, .name _ _, _, .root _ => none
  | _, .op _ f ds, _, .root _ => some ⟨f, fun i => .sub i (.root (ds i))⟩
  | _, _, _, .sub i w => (POcc.form w).map (fun x => ⟨x.1, fun j => .sub i (x.2 j)⟩)

theorem POcc.form_root_name {q : Q} (a : C q) :
    POcc.form (POcc.root (PTree.name (S := S) q a)) = none := rfl

theorem POcc.form_root_op {q : Q} (f : S.Op q) (ds : ∀ i, PTree S (S.arg f i)) :
    POcc.form (POcc.root (PTree.op q f ds)) = some ⟨f, fun i => POcc.sub i (POcc.root (ds i))⟩ :=
  rfl

theorem POcc.form_sub {q : Q} {f : S.Op q} {ds : ∀ i, PTree S (S.arg f i)} (i : Fin (S.arity f))
    {q' : Q} (w : POcc S (ds i) q') :
    POcc.form (POcc.sub i w) =
      (POcc.form w).map (fun x => ⟨x.1, fun j => POcc.sub i (x.2 j)⟩) := rfl

theorem POcc.form_val : ∀ {q : Q} {d : PTree S q} {q' : Q} (w : POcc S d q') {g : S.Op q'}
    {p : ∀ j, POcc S d (S.arg g j)}, w.form = some ⟨g, p⟩ →
    w.val = strictRun S g (fun j => (p j).val)
  | _, .name _ _, _, .root _, g, p, h => by
    rw [POcc.form_root_name] at h
    cases h
  | _, .op _ f ds, _, .root _, g, p, h => by
    rw [POcc.form_root_op] at h
    cases h
    rfl
  | _, _, _, .sub i w, g, p, h => by
    rw [POcc.form_sub] at h
    cases hw : POcc.form w with
    | none => rw [hw] at h; cases h
    | some x =>
      obtain ⟨g0, p0⟩ := x
      rw [hw] at h
      cases h
      exact POcc.form_val w hw

theorem POcc.form_height : ∀ {q : Q} {d : PTree S q} {q' : Q} (w : POcc S d q') {g : S.Op q'}
    {p : ∀ j, POcc S d (S.arg g j)}, w.form = some ⟨g, p⟩ → ∀ j, (p j).height < w.height
  | _, .name _ _, _, .root _, g, p, h => by
    rw [POcc.form_root_name] at h
    cases h
  | _, .op _ f ds, _, .root _, g, p, h => by
    rw [POcc.form_root_op] at h
    cases h
    intro j
    exact PTree.size_lt ds j
  | _, _, _, .sub i w, g, p, h => by
    rw [POcc.form_sub] at h
    cases hw : POcc.form w with
    | none => rw [hw] at h; cases h
    | some x =>
      obtain ⟨g0, p0⟩ := x
      rw [hw] at h
      cases h
      intro j
      exact POcc.form_height w hw j

/-- The occurrences of subterms with a defined value. -/
abbrev DOcc {q : Q} (d : PTree S q) (q' : Q) : Type := {w : POcc S d q' // w.val.isSome}

theorem POcc.form_defined {q : Q} {d : PTree S q} {q' : Q} {w : POcc S d q'} {g : S.Op q'}
    {p : ∀ j, POcc S d (S.arg g j)} (hf : w.form = some ⟨g, p⟩) (hw : w.val.isSome)
    (j : Fin (S.arity g)) : (p j).val.isSome := by
  rw [POcc.form_val w hf] at hw
  by_cases h : ∀ i, ((p i).val).isSome
  · exact h j
  · have e : strictRun S g (fun i => (p i).val) = none := dif_neg h
    rw [e] at hw
    cases hw

/-- The formation of an occurrence with a defined value: the children have defined values. -/
def POcc.formV {q : Q} {d : PTree S q} {q' : Q} (v : DOcc d q') :
    Option (Σ g : S.Op q', ∀ j, DOcc d (S.arg g j)) :=
  match h : v.1.form with
  | none => none
  | some ⟨g, p⟩ => some ⟨g, fun j => ⟨p j, POcc.form_defined h v.2 j⟩⟩

theorem POcc.formV_of_form {q : Q} {d : PTree S q} {q' : Q} {v : DOcc d q'} {g : S.Op q'}
    {p : ∀ j, POcc S d (S.arg g j)} (hf : v.1.form = some ⟨g, p⟩) :
    POcc.formV v = some ⟨g, fun j => ⟨p j, POcc.form_defined hf v.2 j⟩⟩ := by
  unfold POcc.formV
  split
  · rename_i h
    rw [hf] at h
    cases h
  · rename_i g' p' h
    rw [hf] at h
    cases h
    rfl

theorem POcc.form_of_formV {q : Q} {d : PTree S q} {q' : Q} {v : DOcc d q'} {g : S.Op q'}
    {p' : ∀ j, DOcc d (S.arg g j)} (h : POcc.formV v = some ⟨g, p'⟩) :
    v.1.form = some ⟨g, fun j => (p' j).1⟩ := by
  unfold POcc.formV at h
  split at h
  · cases h
  · rename_i g' p heq
    cases h
    exact heq

/-- The step from an occurrence of `op q f ds` to an occurrence inside an argument. -/
def POcc.down {q : Q} {f : S.Op q} {ds : ∀ i, PTree S (S.arg f i)} {q' : Q} :
    POcc S (PTree.op q f ds) q' → Option (Σ i : Fin (S.arity f), Σ q'', POcc S (ds i) q'')
  | .root _ => none
  | .sub i w => some ⟨i, _, w⟩

theorem PTree.finite_occ : ∀ {q : Q} (d : PTree S q), Finite (Σ q', POcc S d q')
  | _, .name q a => by
    haveI : Subsingleton (Σ q', POcc S (PTree.name (S := S) q a) q') := ⟨by
      rintro ⟨q1, v1⟩ ⟨q2, v2⟩
      cases v1
      cases v2
      rfl⟩
    infer_instance
  | _, .op q f ds => by
    haveI : ∀ i, Finite (Σ q', POcc S (ds i) q') := fun i => PTree.finite_occ (ds i)
    haveI : Finite (Σ i : Fin (S.arity f), Σ q', POcc S (ds i) q') := inferInstance
    haveI : Finite (Option (Σ i : Fin (S.arity f), Σ q', POcc S (ds i) q')) :=
      Finite.of_equiv _ (Equiv.optionEquivSumPUnit.{0, 0} _).symm
    refine Finite.of_injective
      (β := Option (Σ i : Fin (S.arity f), Σ q', POcc S (ds i) q'))
      (fun x : Σ q', POcc S (PTree.op q f ds) q' => POcc.down x.2) ?_
    rintro ⟨q1, v1⟩ ⟨q2, v2⟩ h
    cases v1 with
    | root _ =>
      cases v2 with
      | root _ => rfl
      | sub j w => cases h
    | sub i w =>
      cases v2 with
      | root _ => cases h
      | sub j w' =>
        have h' := Option.some.inj h
        cases h'
        rfl

theorem PTree.finite_docc {q : Q} (d : PTree S q) : Finite (Σ q', DOcc d q') := by
  haveI := PTree.finite_occ d
  refine Finite.of_injective (fun x : Σ q', DOcc d q' => (⟨x.1, x.2.1⟩ : Σ q', POcc S d q')) ?_
  rintro ⟨q1, w1, h1⟩ ⟨q2, w2, h2⟩ h
  have h' : (⟨q1, w1⟩ : Σ q', POcc S d q') = ⟨q2, w2⟩ := h
  cases h'
  rfl

/-- The term graph of a parse tree restricted to the subterms with a defined value: the vertices are
the occurrences of subterms with a defined value, the occurrence of `f(t₁, …, t_m)` is formed by `f` from
the occurrences of the arguments, an occurrence of a name is not formed. -/
def ptGraph {q : Q} (d : PTree S q) : TermGraph S (fun _ => Set.univ) where
  V q' := DOcc d q'
  finite := PTree.finite_docc d
  formation := fun {_} v => POcc.formV v
  value := fun {_} v => v.1.val.get v.2
  formed_value := by
    intro q' v g p' h
    have hf := POcc.form_of_formV h
    have hval := POcc.form_val v.1 hf
    have hj : ∀ j, ((p' j).1.val).isSome := fun j => (p' j).2
    have hS : strictRun S g (fun j => (p' j).1.val) =
        S.run g (fun j => (p' j).1.val.get (hj j)) := dif_pos hj
    show S.run g (fun j => (p' j).1.val.get (p' j).2) = some (v.1.val.get v.2)
    rw [Option.some_get v.2, hval, hS]
  elementary_value := fun _ _ => Set.mem_univ _
  acyclic := acyclic_of_rank (V := fun q' => DOcc d q') (fun {_} v => POcc.formV v)
    (fun a => a.2.1.height) (by
      rintro a b ⟨g, p', hform, i, rfl⟩
      exact POcc.form_height b.2.1 (POcc.form_of_formV hform) i)

/-- The empty term graph. -/
def emptyTermGraph : TermGraph S (fun _ => Set.univ) where
  V _ := Empty
  finite := by
    haveI : IsEmpty (Σ _ : Q, Empty) := ⟨fun x => x.2.elim⟩
    infer_instance
  formation := fun {_} v => Empty.elim v
  value := fun {_} v => Empty.elim v
  formed_value := fun v => Empty.elim v
  elementary_value := fun v => Empty.elim v
  acyclic := fun v => Empty.elim v.2

open Classical in
/-- The term graph of a configuration of the language of the full signature (Definition 235): the parse
tree of its term restricted to the subterms with a defined value (`ptGraph`); the empty graph if the
string is not a term. -/
def termGraphOf (c : Σ q : Q, List (TSym S) × Option (C q) × Bool) :
    TermGraph S (fun _ => Set.univ) :=
  if h : Nonempty (TD S c.1 c.2.1) then ptGraph (TD.toPTree (Classical.choice h))
  else emptyTermGraph

theorem termGraphOf_eq {q : Q} {t : List (TSym S)} (d : TD S q t) (s : Option (C q)) (y : Bool) :
    termGraphOf (⟨q, t, s, y⟩ : Σ q : Q, List (TSym S) × Option (C q) × Bool) =
      ptGraph (TD.toPTree d) := by
  have h : Nonempty (TD S q t) := ⟨d⟩
  simp only [termGraphOf, dif_pos h, Subsingleton.elim (Classical.choice h) d]

theorem option_get_congr {α : Type} {o o' : Option α} (e : o = o') (h : o.isSome) (h' : o'.isSome) :
    o.get h = o'.get h' := by
  subst e
  rfl

theorem termGraphOf_root {q : Q} {t : List (TSym S)} (d : TD S q t) (s : Option (C q)) (y : Bool)
    (hv : (TD.val S d).isSome) :
    ∃ v : (termGraphOf (⟨q, t, s, y⟩ : Σ q : Q, List (TSym S) × Option (C q) × Bool)).V q,
      (termGraphOf (⟨q, t, s, y⟩ : Σ q : Q, List (TSym S) × Option (C q) × Bool)).value v =
        (TD.val S d).get hv := by
  rw [termGraphOf_eq d s y]
  have hv' : (POcc.root (TD.toPTree d)).val.isSome := by
    show (PTree.val (TD.toPTree d)).isSome
    rw [TD.val_toPTree]
    exact hv
  exact ⟨⟨POcc.root _, hv'⟩, option_get_congr (TD.val_toPTree d) _ _⟩

theorem ptGraph_use {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (hs : (S.run f a).isSome) :
    ∃ (v : (ptGraph (PTree.op q f (fun i => PTree.name (S.arg f i) (a i)))).V q)
      (p : ∀ i, (ptGraph (PTree.op q f (fun i => PTree.name (S.arg f i) (a i)))).V (S.arg f i)),
      (ptGraph (PTree.op q f (fun i => PTree.name (S.arg f i) (a i)))).formation v = some ⟨f, p⟩ ∧
        ∀ i, (ptGraph (PTree.op q f (fun i => PTree.name (S.arg f i) (a i)))).value (p i) = a i := by
  have hv : (POcc.root (PTree.op q f (fun i => PTree.name (S.arg f i) (a i)))).val.isSome := by
    have h : ∀ i, (some (a i) : Option (C (S.arg f i))).isSome := fun _ => rfl
    show (strictRun S f (fun i => some (a i))).isSome
    have e : strictRun S f (fun i => some (a i)) = S.run f a := by
      unfold strictRun
      rw [dif_pos h]
      rfl
    rw [e]
    exact hs
  refine ⟨⟨_, hv⟩, fun i => ⟨POcc.sub i (POcc.root _), rfl⟩, ?_, fun i => rfl⟩
  exact POcc.formV_of_form (v := ⟨_, hv⟩) (g := f)
    (p := fun i => POcc.sub i (POcc.root (PTree.name (S.arg f i) (a i)))) rfl

theorem termGraphOf_use {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (hs : (S.run f a).isSome)
    (s : Option (C q)) (y : Bool) :
    ∃ (v : (termGraphOf (⟨q, useTerm S f a, s, y⟩ :
        Σ q : Q, List (TSym S) × Option (C q) × Bool)).V q)
      (p : ∀ i, (termGraphOf (⟨q, useTerm S f a, s, y⟩ :
        Σ q : Q, List (TSym S) × Option (C q) × Bool)).V (S.arg f i)),
      (termGraphOf (⟨q, useTerm S f a, s, y⟩ :
        Σ q : Q, List (TSym S) × Option (C q) × Bool)).formation v = some ⟨f, p⟩ ∧
        ∀ i, (termGraphOf (⟨q, useTerm S f a, s, y⟩ :
          Σ q : Q, List (TSym S) × Option (C q) × Bool)).value (p i) = a i := by
  rw [termGraphOf_eq (useTD S f a) s y]
  exact ptGraph_use f a hs

end TermGraphText

end

end LTIntRelease.LTInt.Ch2
