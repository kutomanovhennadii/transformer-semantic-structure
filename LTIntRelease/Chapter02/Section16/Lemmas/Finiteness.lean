/- Chapter 2, Section 2.16: lemmas for Theorem 218 (finiteness of the semantic class). -/
import LTIntRelease.Chapter02.Section16.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

/-! ### Cardinalities of the carriers -/

/-- The number of words over a finite alphabet `A` whose length lies between `m` and `n`. -/
theorem card_list_between (A : Type) [Finite A] (m n : ℕ) :
    Nat.card {w : List A // m ≤ w.length ∧ w.length ≤ n} = ∑ j ∈ Finset.Icc m n, Nat.card A ^ j := by
  classical
  haveI := Fintype.ofFinite A
  let e : {w : List A // m ≤ w.length ∧ w.length ≤ n} ≃ Σ j : Finset.Icc m n, List.Vector A j.1 :=
    { toFun := fun w => ⟨⟨w.1.length, Finset.mem_Icc.mpr w.2⟩, ⟨w.1, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, by
        have h1 := Finset.mem_Icc.mp x.1.2
        rw [x.2.2]
        exact h1⟩
      left_inv := fun w => rfl
      right_inv := by
        rintro ⟨⟨j, hj⟩, ⟨l, hl⟩⟩
        have hl' : l.length = j := hl
        subst hl'
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, card_vector]
  exact Finset.sum_coe_sort (Finset.Icc m n) (fun j => Fintype.card A ^ j)

namespace SpeechGrammar
variable {U B : Type} (G : SpeechGrammar U B)

theorem card_T : Nat.card G.T = Nat.card U * ∑ j ∈ Finset.Icc 0 G.J, (2 * Nat.card B) ^ j := by
  haveI := G.finite_B
  have h1 : Nat.card G.T =
      Nat.card U * Nat.card {w : List (B × Bool) // w.length ≤ G.J} := Nat.card_prod _ _
  have h2 : Nat.card {w : List (B × Bool) // w.length ≤ G.J} =
      Nat.card {w : List (B × Bool) // 0 ≤ w.length ∧ w.length ≤ G.J} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun w => by simp))
  have h3 : Nat.card (B × Bool) = 2 * Nat.card B := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    ring
  rw [h1, h2, card_list_between, h3]

/-- The equivalence of the relation expressions with a disjoint union. -/
def relEquiv (B : Type) (K : ℕ) : RelExpr B K ≃ B ⊕ (Unit ⊕ LongWord B K) where
  toFun
    | .base b => .inl b
    | .unknown => .inr (.inl ())
    | .composite w => .inr (.inr w)
  invFun
    | .inl b => .base b
    | .inr (.inl _) => .unknown
    | .inr (.inr w) => .composite w
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    intro x
    rcases x with b | _ | w <;> rfl

theorem card_L : Nat.card G.L = ∑ k ∈ Finset.Icc 2 G.K, Nat.card B ^ k := by
  haveI := G.finite_B
  exact card_list_between B 2 G.K

theorem card_R : Nat.card G.R = Nat.card B + 1 + ∑ k ∈ Finset.Icc 2 G.K, Nat.card B ^ k := by
  haveI := G.finite_B
  haveI := finite_long_word B G.K
  have h1 : Nat.card G.R = Nat.card (B ⊕ (Unit ⊕ LongWord B G.K)) :=
    Nat.card_congr (relEquiv B G.K)
  have hu : Nat.card Unit = 1 := by simp
  rw [h1, Nat.card_sum, Nat.card_sum, hu]
  have h2 : Nat.card (LongWord B G.K) = ∑ k ∈ Finset.Icc 2 G.K, Nat.card B ^ k :=
    card_list_between B 2 G.K
  rw [h2]
  ring

theorem card_P : Nat.card G.P = Nat.card G.T ^ 2 * Nat.card G.R := by
  haveI := G.finite_U
  haveI := G.finite_B
  let e : G.P ≃ G.T × (G.R × G.T) :=
    { toFun := fun p => (p.src, p.rel, p.dst)
      invFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_prod G.T (G.R × G.T), Nat.card_prod G.R G.T]
  ring

theorem card_C : Nat.card G.C =
    ∑ d ∈ Finset.Icc 1 (min G.D (Nat.card G.P)), (Nat.card G.P).choose d := by
  classical
  haveI := G.finite_U
  haveI := G.finite_B
  haveI : Finite G.P := finite_atom U B G.J G.K
  haveI := Fintype.ofFinite G.P
  have hP : Nat.card G.P = Fintype.card G.P := Nat.card_eq_fintype_card
  have h1 : Nat.card G.C = (Finset.univ.filter
      (fun s : Finset G.P => s.Nonempty ∧ s.card ≤ G.D)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : (Finset.univ.filter (fun s : Finset G.P => s.Nonempty ∧ s.card ≤ G.D)) =
      (Finset.Icc 1 G.D).biUnion (fun d => Finset.powersetCard d (Finset.univ : Finset G.P)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨hne, hc⟩
      exact ⟨s.card, ⟨Finset.card_pos.mpr hne, hc⟩, rfl⟩
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
      exact ⟨Finset.card_pos.mp h1, h2⟩
  have h3 : ((Finset.Icc 1 G.D).biUnion
      (fun d => Finset.powersetCard d (Finset.univ : Finset G.P))).card =
      ∑ d ∈ Finset.Icc 1 G.D, (Fintype.card G.P).choose d := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.card_powersetCard, Finset.card_univ]
    · intro x _ y _ hxy
      show Disjoint (Finset.powersetCard x (Finset.univ : Finset G.P))
        (Finset.powersetCard y (Finset.univ : Finset G.P))
      rw [Finset.disjoint_left]
      intro s hs hs'
      rw [Finset.mem_powersetCard] at hs hs'
      exact hxy (hs.2.symm.trans hs'.2)
  rw [h1, h2, h3, hP]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_Icc] at hd ⊢
    omega
  · intro d hd hd'
    rw [Finset.mem_Icc] at hd hd'
    apply Nat.choose_eq_zero_of_lt
    omega

end SpeechGrammar

/-! ### Finiteness of the grammar -/

theorem finite_tok (U B : Type) [Finite U] [Finite B] : Finite (Tok U B) := by
  let c : Fin 21 → Tok U B :=
    ![.ambiguous, .unknown, .successors, .predecessors, .po, .ot, .thenWord, .pathWord, .kWord,
      .someWord, .iz, .linked, .reverseWord, .sWord, .someOblique, .directly, .precedes, .follows,
      .za, .andWord, .means]
  let dec : U ⊕ (U ⊕ (B ⊕ Fin 21)) → Tok U B := fun x =>
    match x with
    | .inl a => .name a
    | .inr (.inl a) => .aliasName a
    | .inr (.inr (.inl b)) => .base b
    | .inr (.inr (.inr i)) => c i
  refine Finite.of_surjective dec ?_
  intro t
  cases t with
  | name a => exact ⟨.inl a, rfl⟩
  | aliasName a => exact ⟨.inr (.inl a), rfl⟩
  | base b => exact ⟨.inr (.inr (.inl b)), rfl⟩
  | ambiguous => exact ⟨.inr (.inr (.inr 0)), rfl⟩
  | unknown => exact ⟨.inr (.inr (.inr 1)), rfl⟩
  | successors => exact ⟨.inr (.inr (.inr 2)), rfl⟩
  | predecessors => exact ⟨.inr (.inr (.inr 3)), rfl⟩
  | po => exact ⟨.inr (.inr (.inr 4)), rfl⟩
  | ot => exact ⟨.inr (.inr (.inr 5)), rfl⟩
  | thenWord => exact ⟨.inr (.inr (.inr 6)), rfl⟩
  | pathWord => exact ⟨.inr (.inr (.inr 7)), rfl⟩
  | kWord => exact ⟨.inr (.inr (.inr 8)), rfl⟩
  | someWord => exact ⟨.inr (.inr (.inr 9)), rfl⟩
  | iz => exact ⟨.inr (.inr (.inr 10)), rfl⟩
  | linked => exact ⟨.inr (.inr (.inr 11)), rfl⟩
  | reverseWord => exact ⟨.inr (.inr (.inr 12)), rfl⟩
  | sWord => exact ⟨.inr (.inr (.inr 13)), rfl⟩
  | someOblique => exact ⟨.inr (.inr (.inr 14)), rfl⟩
  | directly => exact ⟨.inr (.inr (.inr 15)), rfl⟩
  | precedes => exact ⟨.inr (.inr (.inr 16)), rfl⟩
  | follows => exact ⟨.inr (.inr (.inr 17)), rfl⟩
  | za => exact ⟨.inr (.inr (.inr 18)), rfl⟩
  | andWord => exact ⟨.inr (.inr (.inr 19)), rfl⟩
  | means => exact ⟨.inr (.inr (.inr 20)), rfl⟩

theorem finite_nt (U B : Type) [Finite U] [Finite B] (J K D : ℕ) : Finite (NT U B J K D) := by
  letI := finite_obj U B J
  letI := finite_rel B K
  letI := finite_atom U B J K
  letI := finite_conj U B J K D
  letI := finite_long_word B K
  letI := finite_word B K
  let enc : NT U B J K D → U ⊕ (B ⊕ (Unit ⊕ (ObjExpr U B J ⊕ (Word B K ⊕ (RelExpr B K ⊕
      (Atom U B J K ⊕ (Conj U B J K D ⊕ Law B K))))))) := fun x =>
    match x with
    | .name a => .inl a
    | .base b => .inr (.inl b)
    | .unknown => .inr (.inr (.inl ()))
    | .np t => .inr (.inr (.inr (.inl t)))
    | .word w => .inr (.inr (.inr (.inr (.inl w))))
    | .rel r => .inr (.inr (.inr (.inr (.inr (.inl r)))))
    | .prop p => .inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))
    | .conj c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))
    | .law l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr l)))))))
  exact Finite.of_injective enc (by
    intro a b h
    cases a <;> cases b <;> simp_all [enc])

namespace SpeechGrammar
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

theorem finite_rules : {r : NT U B G.J G.K G.D × List (Sym U B G.J G.K G.D) |
    G.rule r.1 r.2}.Finite := by
  haveI := G.finite_U
  haveI := G.finite_B
  haveI := finite_tok U B
  haveI := finite_nt U B G.J G.K G.D
  haveI : Finite (Sym U B G.J G.K G.D) := inferInstanceAs (Finite (Sum (Tok U B) (NT U B G.J G.K G.D)))
  haveI := finite_bounded_list (Sym U B G.J G.K G.D) 11
  have hfin : Finite {r : NT U B G.J G.K G.D × List (Sym U B G.J G.K G.D) // r.2.length ≤ 11} :=
    Finite.of_injective
      (fun r => (r.1.1, (⟨r.1.2, r.2⟩ : {rhs : List (Sym U B G.J G.K G.D) // rhs.length ≤ 11})))
      (by
        rintro ⟨⟨n, l⟩, h⟩ ⟨⟨n', l'⟩, h'⟩ he
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rfl)
  haveI : Finite ↥{r : NT U B G.J G.K G.D × List (Sym U B G.J G.K G.D) | r.2.length ≤ 11} := hfin
  refine Set.Finite.subset
    (Set.toFinite {r : NT U B G.J G.K G.D × List (Sym U B G.J G.K G.D) | r.2.length ≤ 11}) ?_
  intro r hr
  exact rule_rhs_bound hr

theorem finite_strings (N : ℕ) : {x : List (Tok U B) | ∃ q, (G.Sem (N : ℕ∞) q x).Nonempty}.Finite := by
  haveI := G.finite_U
  haveI := G.finite_B
  haveI := finite_tok U B
  haveI := finite_bounded_list (Tok U B) N
  haveI : Finite ↥{x : List (Tok U B) | x.length ≤ N} :=
    (inferInstance : Finite {xs : List (Tok U B) // xs.length ≤ N})
  refine Set.Finite.subset (Set.toFinite {x : List (Tok U B) | x.length ≤ N}) ?_
  rintro x ⟨q, s, hs⟩
  obtain ⟨c, hc, hy, -⟩ := hs
  have h1 : (c.1.yield.length : ℕ∞) ≤ N := hc
  have h2 : c.1.yield.map Tok.word = x := hy
  have h3 : c.1.yield.length ≤ N := by exact_mod_cast h1
  rw [← h2]
  show (List.map Tok.word c.1.yield).length ≤ N
  rw [List.length_map]
  exact h3

end SpeechGrammar

/-! ### Finiteness of the set of parse trees of a string -/

/-- The number of vertices of a rule tree. -/
def RuleTree.size {U B : Type} : {q : Cat} → RuleTree U B q → ℕ
  | _, .nameCanon _ => 1
  | _, .nameAlias _ => 1
  | _, .nameAmbA => 1
  | _, .nameAmbD => 1
  | _, .base _ => 1
  | _, .unknown => 1
  | _, .npName n => 1 + n.size
  | _, .npNext _ b t => 1 + b.size + t.size
  | _, .wordOne b => 1 + b.size
  | _, .wordMore b w => 1 + b.size + w.size
  | _, .relBase b => 1 + b.size
  | _, .relUnknown u => 1 + u.size
  | _, .relPath w => 1 + w.size
  | _, .propLong _ t r t' => 1 + t.size + r.size + t'.size
  | _, .propShort _ a b => 1 + a.size + b.size
  | _, .conjOne p => 1 + p.size
  | _, .conjMore c c' => 1 + c.size + c'.size
  | _, .law u w => 1 + u.size + w.size

theorem RuleTree.size_pos {U B : Type} {q : Cat} (t : RuleTree U B q) : 0 < t.size := by
  cases t <;> simp [RuleTree.size]

/-- The types whose trees have one vertex to spare in the estimate of the number of vertices. -/
def Cat.waste : Cat → ℕ
  | .name => 1
  | .base => 1
  | .unknown => 1
  | .prop => 1
  | _ => 0

/-- The number of vertices is at most twice the length of the yield (there are no empty
productions, and a chain of unary rules adds at most one vertex per terminal). -/
theorem RuleTree.size_le {U B : Type} {q : Cat} (t : RuleTree U B q) :
    t.size + q.waste ≤ 2 * t.yield.length := by
  induction t with
  | npNext p b t ihb iht =>
    cases p <;> simp_all [RuleTree.size, RuleTree.yield, Cat.waste] <;> omega
  | propLong r t r' t' iht ihr iht' =>
    cases r <;> simp_all [RuleTree.size, RuleTree.yield, Cat.waste] <;> omega
  | propShort r a b iha ihb =>
    cases r <;> simp_all [RuleTree.size, RuleTree.yield, Cat.waste] <;> omega
  | _ => simp_all [RuleTree.size, RuleTree.yield, Cat.waste] <;> omega

theorem finite_size {U B : Type} [Finite U] [Finite B] :
    ∀ (m : ℕ) (q : Cat), {t : RuleTree U B q | t.size ≤ m}.Finite := by
  intro m
  induction m with
  | zero =>
    intro q
    refine Set.Finite.subset Set.finite_empty (fun t ht => ?_)
    have h1 : t.size ≤ 0 := ht
    have := t.size_pos
    omega
  | succ m ih =>
    intro q
    cases q with
    | name =>
      refine Set.Finite.subset
        ((((Set.finite_range (RuleTree.nameCanon (U := U) (B := B))).union
          (Set.finite_range (RuleTree.nameAlias (U := U) (B := B)))).union
          (Set.finite_singleton (RuleTree.nameAmbA : RuleTree U B .name))).union
          (Set.finite_singleton (RuleTree.nameAmbD : RuleTree U B .name))) ?_
      intro t _
      cases t <;> simp
    | base =>
      refine Set.Finite.subset (Set.finite_range (RuleTree.base (U := U) (B := B))) ?_
      intro t _
      cases t
      simp
    | unknown =>
      refine Set.Finite.subset (Set.finite_singleton (RuleTree.unknown : RuleTree U B .unknown)) ?_
      intro t _
      cases t
      simp
    | np =>
      refine Set.Finite.subset
        (((ih .name).image RuleTree.npName).union
          ((Set.finite_univ.prod ((ih .base).prod (ih .np))).image
            (fun x : Bool × RuleTree U B .base × RuleTree U B .np => RuleTree.npNext x.1 x.2.1 x.2.2)))
        ?_
      intro t ht
      have ht' : t.size ≤ m + 1 := ht
      cases t with
      | npName n =>
        left
        refine ⟨n, ?_, rfl⟩
        simp only [RuleTree.size] at ht'
        show n.size ≤ m
        omega
      | npNext p b t' =>
        right
        simp only [RuleTree.size] at ht'
        exact ⟨(p, b, t'), ⟨trivial, (by show b.size ≤ m; omega), (by show t'.size ≤ m; omega)⟩, rfl⟩
    | word =>
      refine Set.Finite.subset
        (((ih .base).image RuleTree.wordOne).union
          (((ih .base).prod (ih .word)).image
            (fun x : RuleTree U B .base × RuleTree U B .word => RuleTree.wordMore x.1 x.2))) ?_
      intro t ht
      have ht' : t.size ≤ m + 1 := ht
      cases t with
      | wordOne b =>
        left
        simp only [RuleTree.size] at ht'
        exact ⟨b, (by show b.size ≤ m; omega), rfl⟩
      | wordMore b w =>
        right
        simp only [RuleTree.size] at ht'
        exact ⟨(b, w), ⟨(by show b.size ≤ m; omega), (by show w.size ≤ m; omega)⟩, rfl⟩
    | rel =>
      refine Set.Finite.subset
        ((((ih .base).image RuleTree.relBase).union ((ih .unknown).image RuleTree.relUnknown)).union
          ((ih .word).image RuleTree.relPath)) ?_
      intro t ht
      have ht' : t.size ≤ m + 1 := ht
      cases t with
      | relBase b =>
        left; left
        simp only [RuleTree.size] at ht'
        exact ⟨b, (by show b.size ≤ m; omega), rfl⟩
      | relUnknown u =>
        left; right
        simp only [RuleTree.size] at ht'
        exact ⟨u, (by show u.size ≤ m; omega), rfl⟩
      | relPath w =>
        right
        simp only [RuleTree.size] at ht'
        exact ⟨w, (by show w.size ≤ m; omega), rfl⟩
    | prop =>
      refine Set.Finite.subset
        (((Set.finite_univ.prod ((ih .np).prod ((ih .rel).prod (ih .np)))).image
            (fun x : Bool × RuleTree U B .np × RuleTree U B .rel × RuleTree U B .np =>
              RuleTree.propLong x.1 x.2.1 x.2.2.1 x.2.2.2)).union
          ((Set.finite_univ.prod ((ih .name).prod (ih .name))).image
            (fun x : Bool × RuleTree U B .name × RuleTree U B .name =>
              RuleTree.propShort x.1 x.2.1 x.2.2))) ?_
      intro t ht
      have ht' : t.size ≤ m + 1 := ht
      cases t with
      | propLong r t1 r1 t2 =>
        left
        simp only [RuleTree.size] at ht'
        exact ⟨(r, t1, r1, t2), ⟨trivial, (by show t1.size ≤ m; omega),
          (by show r1.size ≤ m; omega), (by show t2.size ≤ m; omega)⟩, rfl⟩
      | propShort r a b =>
        right
        simp only [RuleTree.size] at ht'
        exact ⟨(r, a, b), ⟨trivial, (by show a.size ≤ m; omega), (by show b.size ≤ m; omega)⟩, rfl⟩
    | conj =>
      refine Set.Finite.subset
        (((ih .prop).image RuleTree.conjOne).union
          (((ih .conj).prod (ih .conj)).image
            (fun x : RuleTree U B .conj × RuleTree U B .conj => RuleTree.conjMore x.1 x.2))) ?_
      intro t ht
      have ht' : t.size ≤ m + 1 := ht
      cases t with
      | conjOne p =>
        left
        simp only [RuleTree.size] at ht'
        exact ⟨p, (by show p.size ≤ m; omega), rfl⟩
      | conjMore c c' =>
        right
        simp only [RuleTree.size] at ht'
        exact ⟨(c, c'), ⟨(by show c.size ≤ m; omega), (by show c'.size ≤ m; omega)⟩, rfl⟩
    | law =>
      refine Set.Finite.subset
        (((ih .unknown).prod (ih .word)).image
          (fun x : RuleTree U B .unknown × RuleTree U B .word => RuleTree.law x.1 x.2)) ?_
      intro t ht
      have ht' : t.size ≤ m + 1 := ht
      cases t with
      | law u w =>
        simp only [RuleTree.size] at ht'
        exact ⟨(u, w), ⟨(by show u.size ≤ m; omega), (by show w.size ≤ m; omega)⟩, rfl⟩

/-- A string of the alphabet of the paper admits finitely many rule trees of every type. -/
theorem finite_trees_of_yield {U B : Type} [Finite U] [Finite B] (x : List (Tok U B)) (q : Cat) :
    {t : RuleTree U B q | t.yield.map Tok.word = x}.Finite := by
  refine Set.Finite.subset (finite_size (2 * x.length) q) ?_
  intro t ht
  have h1 : t.yield.map Tok.word = x := ht
  have h2 := t.size_le
  have h3 : t.yield.length = x.length := by rw [← h1, List.length_map]
  show t.size ≤ 2 * x.length
  omega

end

end LTIntRelease.LTInt.Ch2
