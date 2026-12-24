/- Shared formal support for the paper results.
In the paper: Section 1.5.
Related paper statements: Definition 70, Proposition 71. -/
import LTIntRelease.Support.LTabs.A06.Operations

namespace LTIntRelease.LTabs.A09
open LTIntRelease.LTabs.A06

/- Paper: Definition 70 "Consistent intervention" (Section 1.5);
   Proposition 71 "Transport of a composition" (Section 1.5). -/
/-- Coordinate transport of a typed partial operation; the domain is transported too. -/
def transport {M N M' N' : Type*} (a : M ≃ M') (b : N ≃ N')
    (I : Intervention M N) : Intervention M' N' :=
  ⟨a.symm ⁻¹' I.dom, fun x => b (I.act (a.symm x))⟩

/- Paper: Definition 70 "Consistent intervention" (Section 1.5). -/
@[simp] theorem transport_dom {M N M' N' : Type*}
    (a : M ≃ M') (b : N ≃ N') (I : Intervention M N) (m : M) :
    a m ∈ (transport a b I).dom ↔ m ∈ I.dom := by
  simp [transport]

/- Paper: Definition 70 "Consistent intervention" (Section 1.5). -/
@[simp] theorem transport_act {M N M' N' : Type*}
    (a : M ≃ M') (b : N ≃ N') (I : Intervention M N) (m : M) :
    (transport a b I).act (a m) = b (I.act m) := by
  simp [transport]

/- Paper: Proposition 71 "Transport of a composition" (Section 1.5). -/
theorem transport_comp {M N P M' N' P' : Type*}
    (a : M ≃ M') (b : N ≃ N') (c : P ≃ P')
    (I : Intervention M N) (J : Intervention N P) :
    transport a c (J.comp I) = (transport b c J).comp (transport a b I) := by
  cases I
  cases J
  simp [transport, Intervention.comp, Function.comp_def]

/- Paper: Proposition 71 "Transport of a composition" (Section 1.5). -/
theorem transport_identity {M M' : Type*} (a : M ≃ M') :
    transport a a (Intervention.identity M) = Intervention.identity M' := by
  simp [transport, Intervention.identity]
  rfl

theorem transport_agrees {M N M' N' : Type*}
    (a : M ≃ M') (b : N ≃ N') (I J : Intervention M N)
    (h : I.Agrees J) : (transport a b I).Agrees (transport a b J) := by
  rcases h with ⟨hd, ha⟩
  constructor
  · simp [transport, hd]
  · intro x hx
    change a.symm x ∈ I.dom at hx
    change b (I.act (a.symm x)) = b (J.act (a.symm x))
    rw [ha _ hx]

/- Paper: Proposition 71 "Transport of a composition" (Section 1.5). -/
/-- Arbitrarily long, heterogeneous chains, in their given order. -/
def chain {M : ℕ → Type*} (I : ∀ l, Intervention (M l) (M (l+1))) :
    (L : ℕ) → Intervention (M 0) (M L)
  | 0 => Intervention.identity (M 0)
  | l+1 => (I l).comp (chain I l)

/- Paper: Proposition 71 "Transport of a composition" (Section 1.5). -/
theorem transport_chain {M N : ℕ → Type*} (a : ∀ l, M l ≃ N l)
    (I : ∀ l, Intervention (M l) (M (l+1))) (L : ℕ) :
    transport (a 0) (a L) (chain I L) =
      chain (fun l => transport (a l) (a (l+1)) (I l)) L := by
  induction L with
  | zero => exact transport_identity (a 0)
  | succ l ih =>
    simp only [chain]
    rw [transport_comp (a 0) (a l) (a (l+1)) (chain I l) (I l), ih]

/-- Evaluation of the same admissible intervention in two representations. -/
theorem observation_transport {M N M' N' P P' V : Type*}
    (a : M ≃ M') (b : N ≃ N') (c : P ≃ P')
    (I : Intervention M N) (I' : Intervention M' N')
    (O : N → P → V) (O' : N' → P' → V)
    (hI : (transport a b I).Agrees I')
    (hO : ∀ n p, O' (b n) (c p) = O n p) (m : M) (p : P)
    (hm : m ∈ I.dom) :
    a m ∈ I'.dom ∧ O' (I'.act (a m)) (c p) = O (I.act m) p := by
  have ha : a m ∈ (transport a b I).dom := (transport_dom a b I m).2 hm
  refine ⟨hI.1 ▸ ha,?_⟩
  rw [← hI.2 _ ha,transport_act,hO]

end LTIntRelease.LTabs.A09
