/- Chapter 2, Section 2.15 of the paper: "New Content of a Composition and Conditional Relevance".
Definitions 204, 207, 209, 211; Propositions 206, 212. Proposition 210 consists of known properties
of the conditional mutual information (Cover and Thomas, Elements of Information Theory, Ch. 2) and is not
formalized. -/
import LTIntRelease.Chapter02.Section15.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

/-! ### Definition 204. Factor of the first constructor and the space of joint contrasts -/

/- Definition 204: `FactorSetting` (the data), `centeredSpace` (`L²₀(μ)`), `firstRolesSpace` (`V_U`),
`secondRolesSpace` (`V_V`) and `jointContrastSpace` (`H₀`) in `Section15/Definitions.lean`, together
with `IsContrastSpace` (an independent contrast space `H ⊆ L²₀(μ)`), `OrthogonalToIndividualRoles`
(`H ⊆ H₀`), the factor of the first constructor `constructorFactor` and
`FactorSetting.IsConstructorFactor`; the Hoeffding--Efron--Stein decomposition and the degree of
interaction are `P01R.IsHES` and `P01R.IsDegree` in `Chapter02/Revised/Contrasts.lean`. Their
existence and uniqueness for independent roles with a product measure is a standard fact (Hoeffding 1948;
Efron and Stein 1981) and is not proved here. -/

/-! ### Proposition 206. Joint contrasts -/

/-- Proposition 206. For the measure `μ` of Definition 204 (positive masses, not necessarily a product):
1. a centered function lies in `H₀` if and only if both of its conditional means vanish;
2. `V_U + V_V + H₀` is direct and equals `L²₀(μ)`, `H₀` is orthogonal to `V_U + V_V`, the dimensions are
   `|U| - 1`, `|V| - 1`, `(|U| - 1)(|V| - 1)`, and for a product measure the three spaces are pairwise
   orthogonal;
3. for `ξ ∈ H₀` and all `g₁(u)`, `g₂(v)` the norm of `ξ - g₁ - g₂` squared is the sum of the squared norms,
   so the best additive approximation is zero (and it is unique);
4. the order of formation and the degree of interaction are independent: for the signs `u, v, w`, in the
   term graphs (Section 2.4) over a signature on the functions of three signs, the function `(uv)w`
   formed by two constructors has order 2 and degree 3, the function `uvw` formed by one ternary
   constructor has order 1 and degree 3, and `S(u, v) = u` followed by `F(S, c) = S` has order 2 and
   degree 1 (for uniform independent signs, with the uniform measure normalized by a constant, which
   does not change the conditional means). The function is the value of the graph at its last node, and
   the order is the order of this node (`TermGraph.order`). -/
theorem joint_contrasts {U V Cls Ctx Res : Type*} [Fintype U] [Fintype V] [Fintype Ctx]
    (D : FactorSetting U V Cls Ctx Res) :
    -- 1. `ξ ∈ H₀` iff `E[ξ | u] = 0` and `E[ξ | v] = 0`
    (∀ ξ ∈ centeredSpace D.mass, ξ ∈ jointContrastSpace D.mass ↔
      ((∀ u, condU D.mass ξ u = 0) ∧ ∀ v, condV D.mass ξ v = 0)) ∧
    -- 2. the decomposition of `L²₀(μ)`
    (Disjoint (firstRolesSpace D.mass) (secondRolesSpace D.mass) ∧
      Disjoint (firstRolesSpace D.mass ⊔ secondRolesSpace D.mass) (jointContrastSpace D.mass) ∧
      firstRolesSpace D.mass ⊔ secondRolesSpace D.mass ⊔ jointContrastSpace D.mass =
        centeredSpace D.mass ∧
      (∀ ξ ∈ jointContrastSpace D.mass, ∀ g ∈ firstRolesSpace D.mass ⊔ secondRolesSpace D.mass,
        ip D.mass ξ g = 0) ∧
      Module.finrank ℝ (firstRolesSpace D.mass) = Fintype.card U - 1 ∧
      Module.finrank ℝ (secondRolesSpace D.mass) = Fintype.card V - 1 ∧
      Module.finrank ℝ (jointContrastSpace D.mass) =
        (Fintype.card U - 1) * (Fintype.card V - 1) ∧
      (∀ (a : U → ℝ) (b : V → ℝ), ∑ u, a u = 1 → ∑ v, b v = 1 →
        D.mass = (fun x => a x.1 * b x.2) →
        (∀ g ∈ firstRolesSpace D.mass, ∀ h ∈ secondRolesSpace D.mass, ip D.mass g h = 0) ∧
        (∀ g ∈ firstRolesSpace D.mass, ∀ ξ ∈ jointContrastSpace D.mass, ip D.mass g ξ = 0) ∧
        (∀ h ∈ secondRolesSpace D.mass, ∀ ξ ∈ jointContrastSpace D.mass,
          ip D.mass h ξ = 0))) ∧
    -- 3. the Pythagorean identity and the best additive approximation
    (∀ ξ ∈ jointContrastSpace D.mass, ∀ (g₁ : U → ℝ) (g₂ : V → ℝ),
      ip D.mass (ξ - ((fun x => g₁ x.1) + fun x => g₂ x.2))
          (ξ - ((fun x => g₁ x.1) + fun x => g₂ x.2)) =
        ip D.mass ξ ξ + ip D.mass ((fun x => g₁ x.1) + fun x => g₂ x.2)
          ((fun x => g₁ x.1) + fun x => g₂ x.2) ∧
      ip D.mass ξ ξ ≤ ip D.mass (ξ - ((fun x => g₁ x.1) + fun x => g₂ x.2))
          (ξ - ((fun x => g₁ x.1) + fun x => g₂ x.2)) ∧
      (ip D.mass (ξ - ((fun x => g₁ x.1) + fun x => g₂ x.2))
          (ξ - ((fun x => g₁ x.1) + fun x => g₂ x.2)) = ip D.mass ξ ξ →
        ((fun x : U × V => g₁ x.1) + fun x : U × V => g₂ x.2) = 0)) ∧
    -- 4. the order of formation and the degree of interaction are independent: the order is that of the
    -- last node of a term graph of Part I (Definition 29) over a signature on the functions of three
    -- signs, the function is the value of the graph at this node
    ((signGraphTwo.value signNodeTwo = f3 ∧ signGraphTwo.order ⟨(), signNodeTwo⟩ = 2 ∧
        IsDegree unifW maskObs f3 3) ∧
      (signGraphOne.value signNodeOne = f3 ∧ signGraphOne.order ⟨(), signNodeOne⟩ = 1 ∧
        IsDegree unifW maskObs f3 3) ∧
      (signGraphFst.value signNodeFst = f1 ∧ signGraphFst.order ⟨(), signNodeFst⟩ = 2 ∧
        IsDegree unifW maskObs f1 1)) := by
  have hpos := D.mass_pos
  have hsum := D.mass_sum
  haveI : Nonempty U := (nonempty_of_sum_one D.mass hsum).1
  haveI : Nonempty V := (nonempty_of_sum_one D.mass hsum).2
  refine ⟨?_, ⟨disjoint_first_second D.mass hpos hsum, disjoint_sup_contrast D.mass hpos hsum,
    sup_contrast_eq_centered D.mass hpos hsum, ?_, ?_, ?_,
    finrank_jointContrastSpace D.mass hpos hsum, ?_⟩, ?_,
    ⟨signGraphTwo_value, signGraphTwo_order, degree_f3⟩,
    ⟨signGraphOne_value, signGraphOne_order, degree_f3⟩,
    ⟨signGraphFst_value, signGraphFst_order, degree_f1⟩⟩
  · intro ξ _
    rw [mem_jointContrastSpace_iff]
    exact contrast_iff_cond D.mass hsum hpos ξ
  · intro ξ hξ g hg
    exact hξ.2 g hg
  · have := finrank_firstRolesSpace D.mass hpos
    omega
  · have := finrank_secondRolesSpace D.mass hpos
    omega
  · intro a b ha hb hmass
    have horth : ∀ ξ ∈ jointContrastSpace D.mass, ∀ g ∈ firstRolesSpace D.mass ⊔
        secondRolesSpace D.mass, ip D.mass g ξ = 0 := by
      intro ξ hξ g hg
      rw [ip_comm]
      exact hξ.2 g hg
    refine ⟨?_, fun g hg ξ hξ => horth ξ hξ g (Submodule.mem_sup_left hg),
      fun h hh ξ hξ => horth ξ hξ h (Submodule.mem_sup_right hh)⟩
    intro g hg h hh
    rw [hmass] at hg hh ⊢
    exact VU_orth_VV a b hb hg hh
  · intro ξ hξ g₁ g₂
    have hξ' : ξ ∈ H0sub D.mass := by
      rwa [jointContrastSpace_eq_H0sub D.mass hsum] at hξ
    have hp := contrast_pythagoras D.mass hξ' g₁ g₂
    refine ⟨hp, contrast_best_additive D.mass (fun x => (hpos x).le) hξ' g₁ g₂, fun heq => ?_⟩
    rw [hp] at heq
    exact ip_self_eq_zero D.mass hpos _ (by linarith)

/-! ### Definition 207. Correlation immunity -/

/- Definition 207: `factorCenteredSpace` (`L²₀(S)`) and `FactorSetting.CorrelationImmune` in
`Section15/Definitions.lean`. -/

/-! ### Definition 209. Conditional relevance of a pattern -/

/- Definition 209: `PrefixContextLaw` (the law on prefixes, contexts and continuations) and
`PrefixContextLaw.relevance` (`K_S = I(S; Y | N, C)`) in `Section15/Definitions.lean`; the conditional
mutual information is `P01R.cmi`. A law of this kind is built from the law of a language and a declared
probability on the pairs (prefix, text context) by `FiniteLanguage.prefixContextLaw`
(`Section15/Definitions.lean`). -/

/-! ### Definition 211. Functionally complete language -/

/- Definition 211: `TextRealization` (the data), `resultClass`, `TextRealization.manClass`,
`TextRealization.FunctionallyComplete` and `TextRealization.DemandedBy` in
`Section15/Definitions.lean`; a manifestation of an object is a nonempty text or a nonempty contiguous
fragment of a text of the language whose term graph contains an occurrence with the value of the object
(`graph`, `man_ne_nil`, `man_value`; the term graph is the one of Definition 123), a declared use is a
nonempty contiguous fragment of a text (`use_occurs`, `FiniteLanguage.IsFragment`) that contains
manifestations of the arguments (`use_args`), a use with a defined result is a fragment of a text whose
term graph contains an occurrence formed by the constructor from occurrences with the values of the
arguments (`use_formed`), and a manifestation of the result occurs in a use (`result_in_use`). A language that is functionally complete and demands the structure
is built for every finite algebra in `Section17.lean`
(`FullSignatureBound.realization`, Proposition 236). -/

/-! ### Proposition 212. Finite separating system of text contexts -/

/-- Proposition 212. Let the algebra be finite and the structure demanded by the language.
1. There is a family of at most `∑_q k_q (k_q - 1) / 2` text contexts, `k_q = |C_q / ≈_q|`, such that for
   each pair of distinct classes of one type there are manifestations of the two classes and one of
   the contexts of the family that has positive mass for both manifestations and distinguishes their
   continuation laws.
2. If, moreover, the language is functionally complete, then for each constructor the class of the
   result `f⁺(a)` of a declared tuple is a function of the profile of the contextual continuation laws
   of the corresponding use of positive mass. -/
theorem separating_system_of_contexts {Q : Type*} [Fintype Q] {C : Q → Type*}
    [∀ q, Finite (C q)] {Y : Q → Type*} {A0 : ∀ q, Set (C q)} {Sym : Type u} [Fintype Sym]
    [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    (S : P01.Signature Q C) (O : ∀ q, C q → Y q)
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (R : TextRealization S A0 L)
    (hdem : R.DemandedBy O) :
    -- 1. a separating family of text contexts of bounded size
    (∃ F : Finset (List Sym),
      F.card ≤ ∑ q, Nat.card (Quotient (P01.contextEquiv_setoid S O q)) *
        (Nat.card (Quotient (P01.contextEquiv_setoid S O q)) - 1) / 2 ∧
      ∀ (q : Q) (κ κ' : Quotient (P01.contextEquiv_setoid S O q)), κ ≠ κ' →
        ∃ x ∈ R.manClass O q κ, ∃ x' ∈ R.manClass O q κ', ∃ c ∈ F,
          L.IsTextContext {x, x'} c ∧ L.ctxLaw x c ≠ L.ctxLaw x' c) ∧
    -- 2. under functional completeness the class of a result is determined by the laws of the use
    (R.FunctionallyComplete O → ∀ {q : Q} (f : S.Op q),
      ∃ dec : (List Sym → Option (List Sym → ℝ)) → Option (Quotient (P01.contextEquiv_setoid S O q)),
        ∀ a ∈ R.declared f, ((S.run f a).isSome ∨ R.undefinedDeclared) →
          ∀ u ∈ R.use f a, 0 < L.P u → dec (L.ctxProfile u) = resultClass S O f a) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hsep⟩ := separating_family
      (Cls := fun q => Quotient (P01.contextEquiv_setoid S O q))
      (fun q κ κ' c => ∃ x ∈ R.manClass O q κ, ∃ x' ∈ R.manClass O q κ',
        L.IsTextContext {x, x'} c ∧ L.ctxLaw x c ≠ L.ctxLaw x' c)
      (fun q κ κ' c ⟨x, hx, x', hx', hc, hne⟩ =>
        ⟨x', hx', x, hx, by rwa [Set.pair_comm], Ne.symm hne⟩)
      (fun q κ κ' hne => by
        obtain ⟨x, hx, x', hx', c, hc, hne'⟩ := hdem q κ κ' hne
        exact ⟨c, x, hx, x', hx', hc, hne'⟩)
    refine ⟨F, hF, fun q κ κ' hne => ?_⟩
    obtain ⟨c, hcF, x, hx, x', hx', hc, hne'⟩ := hsep q κ κ' hne
    exact ⟨x, hx, x', hx', c, hcF, hc, hne'⟩
  · intro hfc q f
    obtain ⟨dec, hdec⟩ := determined_decoder
      (X := {au : (∀ i, C (S.arg f i)) × List Sym | au.1 ∈ R.declared f ∧
        ((S.run f au.1).isSome ∨ R.undefinedDeclared) ∧ au.2 ∈ R.use f au.1 ∧ 0 < L.P au.2})
      (fun au => L.ctxProfile au.2) (fun au => resultClass S O f au.1)
      (fun au hau au' hau' hprof =>
        (hfc f au.1 hau.1).2.1 hau.2.1 au'.1 hau'.1 hau'.2.1 au.2 hau.2.2.1 au'.2 hau'.2.2.1
          hau.2.2.2 hau'.2.2.2 hprof)
    exact ⟨dec, fun a ha hvis u hu hpu => hdec (a, u) ⟨ha, hvis, hu, hpu⟩⟩

end

end LTIntRelease.LTInt.Ch2
