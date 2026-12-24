/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Helper statements for item 3
of Theorem 758: values of the natural and mixed histories, uniform closeness of runs with
replacements in the normalized profile, and the transfer of the risk. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Laws

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 LTIntRelease.Literature.ModernCausal
noncomputable section

/-! ### Histories -/

section Histories
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}

/-- A history gives one value for each completed subterm. -/
theorem historyValues_length (h : OperationTable S) (D : ℕ → Option (TypedValue C))
    (w : List (TSym S)) {k : ℕ} (hk : k ≤ w.length) : (historyValues h D w k).length = k := by
  induction k with
  | zero => simp [historyValues]
  | succ k ih =>
    have hk' : k < w.length := hk
    have hx : w[k]? = some w[k] := List.getElem?_eq_getElem hk'
    simp only [historyValues, hx, List.length_append, List.length_singleton,
      ih (Nat.le_of_lt hk')]

/-- The values of the first subterms do not change in the remainder of the history. -/
theorem historyValues_prefix (h : OperationTable S) (D : ℕ → Option (TypedValue C))
    (w : List (TSym S)) {k n : ℕ} (hkn : k ≤ n) :
    historyValues h D w k <+: historyValues h D w n := by
  induction n, hkn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n hkn ih =>
    refine ih.trans ?_
    cases hx : w[n]? with
    | none => simp [historyValues, hx]
    | some x =>
      simp only [historyValues, hx]
      exact List.prefix_append _ _

/-- A value that is already formed stays at its place in the later part of the history. -/
theorem historyValues_getElem?_of_le (h : OperationTable S) (D : ℕ → Option (TypedValue C))
    (w : List (TSym S)) {k n j : ℕ} (hkn : k ≤ n) {x : TypedValue C}
    (hj : (historyValues h D w k)[j]? = some x) : (historyValues h D w n)[j]? = some x := by
  obtain ⟨t, ht⟩ := historyValues_prefix h D w hkn
  rw [← ht]
  have hlt : j < (historyValues h D w k).length := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.getElem?_append_left hlt]
  exact hj

/-- The value formed by the symbol number `k`. -/
theorem historyValues_step (h : OperationTable S) (D : ℕ → Option (TypedValue C))
    (w : List (TSym S)) {k : ℕ} {x : TSym S} (hx : w[k]? = some x) :
    (historyValues h D w (k + 1))[k]? =
      some ((D k).getD (applyTable h x ((operands S w k).filterMap ((historyValues h D w k)[·]?)))) := by
  have hk : k ≤ w.length := (List.getElem?_eq_some_iff.mp hx).1.le
  have hlen := historyValues_length h D w hk
  simp only [historyValues, hx]
  rw [List.getElem?_append_right (by rw [hlen]), hlen]
  simp

/-- The parse state after reading a string counts its symbols. -/
theorem historyValues_parse_fst (u : List (TSym S)) (st : ℕ × List ℕ) :
    (u.foldl (parseStep S) st).1 = st.1 + u.length := by
  induction u generalizing st with
  | nil => simp
  | cons x u ih =>
    simp only [List.foldl_cons, ih, parseStep, List.length_cons]
    omega

/-- Reading consecutive terms pushes the addresses of their last symbols. -/
theorem historyValues_parse_blocks (L : List (List (TSym S)))
    (hL : ∀ t ∈ L, ∀ st : ℕ × List ℕ, t.foldl (parseStep S) st =
      (st.1 + t.length, (st.1 + t.length - 1) :: st.2)) :
    ∀ st : ℕ × List ℕ, ∃ R : List ℕ, R.length = L.length ∧
      L.flatten.foldl (parseStep S) st = (st.1 + L.flatten.length, R.reverse ++ st.2) := by
  induction L with
  | nil => intro st; exact ⟨[], rfl, by simp⟩
  | cons t L ih =>
    intro st
    have h1 := hL t (by simp) st
    obtain ⟨R, hR, h2⟩ := ih (fun t' ht' => hL t' (by simp [ht']))
      (st.1 + t.length, (st.1 + t.length - 1) :: st.2)
    refine ⟨(st.1 + t.length - 1) :: R, by simp [hR], ?_⟩
    rw [List.flatten_cons, List.foldl_append, h1, h2]
    simp [List.append_assoc]
    omega

/-- Reading a term pushes the address of its last symbol and nothing else. -/
theorem historyValues_parse_term {q : Q} {t : List (TSym S)} (d : TD S q t) (st : ℕ × List ℕ) :
    t.foldl (parseStep S) st = (st.1 + t.length, (st.1 + t.length - 1) :: st.2) := by
  induction d generalizing st with
  | name q a => simp [parseStep, tsAr]
  | op q f ts ds ih =>
    obtain ⟨R, hR, h2⟩ := historyValues_parse_blocks (List.ofFn ts)
      (fun t ht => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
        exact ih i) st
    rw [List.foldl_append, h2]
    have hR' : R.reverse.length = S.arity f := by simp [hR]
    simp only [List.foldl_cons, List.foldl_nil, parseStep, tsAr, List.drop_left' hR']
    simp [Prod.ext_iff]
    omega

/-- The value of a typed string with a parse tree is the value of the tree. -/
theorem valueOf_eq_termValue (h : OperationTable S) {q : Q} {t : List (TSym S)} (d : TD S q t) :
    valueOf h (q, t) = termValue h d := by
  have hne : Nonempty (TD S q t) := ⟨d⟩
  have hd : hne.some = d := Subsingleton.elim _ _
  simp only [valueOf, dif_pos hne, hd]

/-- The table applied to the values of the operands is the strict totalization. -/
theorem applyTable_ofFn (h : OperationTable S) {q : Q} (f : S.Op q)
    (v : ∀ i, Option (C (S.arg f i))) :
    applyTable h (Sum.inr ⟨q, f⟩) (List.ofFn (fun i => (⟨S.arg f i, v i⟩ : TypedValue C))) =
      ⟨q, strictApply (h q f) v⟩ := by
  classical
  by_cases hs : ∀ i, (v i).isSome
  · have hv : ∀ i, v i = some ((v i).get (hs i)) := fun i => (Option.some_get (hs i)).symm
    have hex : ∃ a : ∀ i, C (S.arg f i),
        List.ofFn (fun i => (⟨S.arg f i, v i⟩ : TypedValue C)) =
          List.ofFn (fun i => (⟨S.arg f i, some (a i)⟩ : TypedValue C)) :=
      ⟨fun i => (v i).get (hs i), by congr; funext i; rw [← hv i]⟩
    simp only [applyTable, dif_pos hex, strictApply, dif_pos hs]
    congr 2
    have hc := hex.choose_spec
    have hinj := List.ofFn_injective hc
    funext i
    have hi := congrFun hinj i
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hi
    have h3 := Option.some.inj ((hv i).symm.trans hi.2)
    first | exact h3 | exact h3.symm
  · have hnex : ¬ ∃ a : ∀ i, C (S.arg f i),
        List.ofFn (fun i => (⟨S.arg f i, v i⟩ : TypedValue C)) =
          List.ofFn (fun i => (⟨S.arg f i, some (a i)⟩ : TypedValue C)) := by
      rintro ⟨a, ha⟩
      apply hs
      intro i
      have hi := congrFun (List.ofFn_injective ha) i
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hi
      rw [hi.2]
      rfl
    simp only [applyTable, dif_neg hnex, strictApply, dif_neg hs]

/-- The addresses of the operands and their values: the induction over the list of operands. -/
theorem historyValues_blocks (h : OperationTable S) (L : List (Q × List (TSym S)))
    (hL : ∀ p ∈ L,
      (∀ st : ℕ × List ℕ, p.2.foldl (parseStep S) st =
        (st.1 + p.2.length, (st.1 + p.2.length - 1) :: st.2)) ∧
      (∀ w a b : List (TSym S), w = a ++ p.2 ++ b →
        (historyValues h (fun _ => none) w (a.length + p.2.length))[a.length + p.2.length - 1]? =
          some ⟨p.1, valueOf h p⟩)) :
    ∀ (w a b : List (TSym S)) (stk : List ℕ), w = a ++ (L.map Prod.snd).flatten ++ b →
      ∃ R : List ℕ, R.length = L.length ∧
        (L.map Prod.snd).flatten.foldl (parseStep S) (a.length, stk) =
          (a.length + (L.map Prod.snd).flatten.length, R.reverse ++ stk) ∧
        R.filterMap (fun j => (historyValues h (fun _ => none) w
            (a.length + (L.map Prod.snd).flatten.length))[j]?) =
          L.map (fun p => (⟨p.1, valueOf h p⟩ : TypedValue C)) := by
  induction L with
  | nil => intro w a b stk _; exact ⟨[], rfl, by simp, rfl⟩
  | cons p L ih =>
    intro w a b stk hw
    obtain ⟨hp1, hp2⟩ := hL p (by simp)
    have hw1 : w = a ++ p.2 ++ ((L.map Prod.snd).flatten ++ b) := by
      rw [hw]; simp [List.append_assoc]
    have hw2 : w = (a ++ p.2) ++ (L.map Prod.snd).flatten ++ b := by
      rw [hw]; simp [List.append_assoc]
    obtain ⟨R, hR, hparse, hlook⟩ := ih (fun p' hp' => hL p' (by simp [hp']))
      w (a ++ p.2) b ((a.length + p.2.length - 1) :: stk) hw2
    have h0 := hp2 w a _ hw1
    have hmono : a.length + p.2.length ≤ a.length + ((p.2 ++ (L.map Prod.snd).flatten).length) := by
      simp
    have h0' := historyValues_getElem?_of_le h (fun _ => none) w hmono h0
    refine ⟨(a.length + p.2.length - 1) :: R, by simp [hR], ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, List.foldl_append, hp1]
      simp only [List.length_append] at hparse
      rw [hparse]
      simp [List.append_assoc]
      omega
    · simp only [List.map_cons, List.flatten_cons, List.filterMap_cons, h0']
      simp only [List.length_append] at hlook ⊢
      rw [add_assoc] at hlook
      rw [hlook]

/-- The value formed at the last symbol of a subterm is the value of the subterm. -/
theorem historyValues_term (h : OperationTable S) {q : Q} {t : List (TSym S)} (d : TD S q t) :
    ∀ w a b : List (TSym S), w = a ++ t ++ b →
      (historyValues h (fun _ => none) w (a.length + t.length))[a.length + t.length - 1]? =
        some ⟨q, valueOf h (q, t)⟩ := by
  induction d with
  | name q c =>
    intro w a b hw
    have hx : w[a.length]? = some (Sum.inl ⟨q, c⟩) := by simp [hw]
    have hs := historyValues_step h (fun _ => none) w hx
    simp only [List.length_singleton, Nat.add_sub_cancel]
    rw [hs, valueOf_eq_termValue h (TD.name q c)]
    simp [applyTable, termValue]
  | op q f ts ds ih =>
    intro w a b hw
    set L : List (Q × List (TSym S)) := List.ofFn (fun i => (S.arg f i, ts i)) with hLdef
    have hmap : L.map Prod.snd = List.ofFn ts := by rw [hLdef, List.map_ofFn]; rfl
    have hL : ∀ p ∈ L,
        (∀ st : ℕ × List ℕ, p.2.foldl (parseStep S) st =
          (st.1 + p.2.length, (st.1 + p.2.length - 1) :: st.2)) ∧
        (∀ w a b : List (TSym S), w = a ++ p.2 ++ b →
          (historyValues h (fun _ => none) w (a.length + p.2.length))[a.length + p.2.length - 1]? =
            some ⟨p.1, valueOf h p⟩) := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨historyValues_parse_term (ds i), ih i⟩
    have hw' : w = a ++ (L.map Prod.snd).flatten ++ ([Sum.inr ⟨q, f⟩] ++ b) := by
      rw [hw, hmap]; simp [List.append_assoc]
    have ha : a.foldl (parseStep S) (0, []) = (a.length, (a.foldl (parseStep S) (0, [])).2) :=
      Prod.ext (by simpa using historyValues_parse_fst a (0, [])) rfl
    obtain ⟨R, hR, hparse, hlook⟩ :=
      historyValues_blocks h L hL w a _ (a.foldl (parseStep S) (0, [])).2 hw'
    have hRar : R.length = S.arity f := by simp [hR, hLdef]
    set F := (L.map Prod.snd).flatten with hF
    have hw'' : w = (a ++ F) ++ (Sum.inr ⟨q, f⟩ :: b) := by rw [hw']; simp
    have hx : w[a.length + F.length]? = some (Sum.inr ⟨q, f⟩) := by
      rw [hw'', List.getElem?_append_right (by simp)]; simp
    have hops : operands S w (a.length + F.length) = R := by
      unfold operands
      rw [hx]
      simp only []
      have htake : w.take (a.length + F.length) = a ++ F := by
        rw [hw'']; exact List.take_left' (by simp)
      rw [htake]
      have hps : parseStack S (a ++ F) = R.reverse ++ (a.foldl (parseStep S) (0, [])).2 := by
        unfold parseStack
        rw [List.foldl_append, ha, hparse]
      rw [hps]
      have hr : R.reverse.length = tsAr S (Sum.inr ⟨q, f⟩) := by simp [tsAr, hRar]
      rw [← hr, List.take_left, List.reverse_reverse]
    have hs := historyValues_step h (fun _ => none) w hx
    have hmapL : L.map (fun p => (⟨p.1, valueOf h p⟩ : TypedValue C)) =
        List.ofFn (fun i => (⟨S.arg f i, termValue h (ds i)⟩ : TypedValue C)) := by
      simp only [hLdef, List.map_ofFn]
      congr 1
      funext i
      simp [valueOf_eq_termValue h (ds i)]
    rw [hops, hlook, hmapL, applyTable_ofFn h f] at hs
    have hlen : a.length + ((List.ofFn ts).flatten ++ [Sum.inr (⟨q, f⟩ : Σ q, S.Op q)]).length =
        (a.length + F.length) + 1 := by
      simp [hF, hmap]
      omega
    rw [hlen, Nat.add_sub_cancel, valueOf_eq_termValue h (TD.op q f ts ds)]
    simp only [Option.getD_none] at hs
    rw [hs]
    rfl

/-- The last value of the natural history is the value of the whole term. -/
theorem historyValues_root (h : OperationTable S) {q : Q} {w : List (TSym S)} (d : TD S q w) :
    (historyValues h (fun _ => none) w w.length).getLast? = some ⟨q, valueOf h (q, w)⟩ := by
  have h1 := historyValues_term h d w [] [] (by simp)
  simp only [List.length_nil, zero_add] at h1
  rw [List.getLast?_eq_getElem?, historyValues_length h _ w le_rfl]
  exact h1

end Histories

/-! ### Uniform closeness of runs -/

section Runs
variable {d : ℕ}

/-- Replacing registers commutes with the packing of the working state. -/
theorem normalizedRun_replaceInScaled_pack (σ : ℝ) (r : ℕ → Fin d → Option ℝ) (v : Stream d) :
    replaceInScaled σ r (mapStream (AnchorSimulation.pack σ) v) =
      mapStream (AnchorSimulation.pack σ) (replaceIn r v) := by
  funext i j
  refine Fin.cases ?_ (fun c => ?_) j
  · simp [replaceInScaled, mapStream, AnchorSimulation.pack]
  · simp only [replaceInScaled, mapStream, replaceIn, AnchorSimulation.pack_succ, Fin.cases_succ]
    cases r i c <;> simp

/-- Replacing registers does not increase the distance. -/
theorem normalizedRun_replaceIn_close (r : ℕ → Fin d → Option ℝ) {u v : Stream d} {e : ℝ}
    (he : 0 ≤ e) (h : Close u v e) : Close (replaceIn r u) (replaceIn r v) e := by
  intro i j
  unfold replaceIn
  cases r i j with
  | none => simpa using h i j
  | some x => simpa using he

/-- Replacing registers by bounded values keeps a state in a cube. -/
theorem normalizedRun_replaceIn_cube (r : ℕ → Fin d → Option ℝ) {u : Stream d} {R : ℝ}
    (hr : ∀ i c x, r i c = some x → |x| ≤ R) (h : Cube R u) : Cube R (replaceIn r u) := by
  intro i j
  unfold replaceIn
  cases hx : r i j with
  | none => simpa using h i j
  | some x => simpa using hr i j x hx

/-- The radii of the reference states never fall below the initial radius. -/
theorem normalizedRun_idealRadius_ge (P : Program d) (R : ℝ) (hR : 0 ≤ R) :
    ∀ l, R ≤ idealRadius P R l := by
  intro l
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    by_cases hl : l < P.depth
    · simp only [idealRadius, dif_pos hl]
      have h0 := idealRadius_nonneg P R hR l
      unfold stepRadius
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
        rowRadius_nonneg (P.op ⟨l, hl⟩) (idealRadius P R l) h0 j)
      linarith
    · simpa only [idealRadius, dif_neg hl] using ih

/-- The reference states of a run with bounded replacements stay in a cube. -/
theorem normalizedRun_replacedRun_cube (P : Program d) (r : Replacement d) (R : ℝ) (hR : 0 ≤ R)
    (hr : ∀ l i c x, r l i c = some x → |x| ≤ R) (u : Stream d) (hu : Cube R u) (l : ℕ)
    (hl : l ≤ P.depth) : Cube (programCube P R) (replacedRun P r u l) := by
  have key : ∀ l, Cube (idealRadius P R l) (replacedRun P r u l) := by
    intro l
    induction l with
    | zero =>
      exact normalizedRun_replaceIn_cube (r 0) (fun i c x hx => hr 0 i c x hx) hu
    | succ l ih =>
      have hge := normalizedRun_idealRadius_ge P R hR (l + 1)
      by_cases hlt : l < P.depth
      · simp only [replacedRun, idealRadius, dif_pos hlt] at hge ⊢
        refine normalizedRun_replaceIn_cube (r (l + 1)) (fun i c x hx => (hr _ i c x hx).trans hge) ?_
        exact step_bound _ _ _ (idealRadius_nonneg P R hR l) ih
      · simp only [replacedRun, idealRadius, dif_neg hlt] at hge ⊢
        exact normalizedRun_replaceIn_cube (r (l + 1)) (fun i c x hx => (hr _ i c x hx).trans hge) ih
  refine cube_mono (key l) ?_
  unfold programCube
  exact Finset.single_le_sum (fun j _ => idealRadius_nonneg P R hR j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

end Runs

/-- A single run: the physical states are the packed working states, and these are close to the
reference states. -/
theorem normalizedRun_close_aux {d : ℕ} {A O : Type} (P : Program d) (emb : A → Work d)
    (out : O → Fin d) (ε : ℝ) (he : 0 < ε) (m : ℕ) (r : Replacement d) (s : ℕ → A)
    (R R₁ δ : ℝ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hloc : ∀ l : Fin P.depth,
      ProgramSimulation.stepCost (Transport.toOp (P.op l)) ε R * BOSCode.q m ≤ δ)
    (href : ∀ l ≤ P.depth, Cube R₁ (replacedRun P r (fun i => emb (s i)) l))
    (hsafe : ∀ l ≤ P.depth, R₁ + δ * errorFactor P l ≤ R) :
    ∀ l ≤ P.depth, ∃ v : Stream d,
      normalizedRun P emb out ε he m r s l =
        mapStream (Modern.modernStack P emb out ε he m).encode v ∧
      Close v (replacedRun P r (fun i => emb (s i)) l) (δ * errorFactor P l) := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨replaceIn (r 0) (fun i => emb (s i)), ?_, ?_⟩
    · exact normalizedRun_replaceInScaled_pack (BOSCode.q m) (r 0) (fun i => emb (s i))
    · intro i j
      simp [replacedRun, errorFactor]
  | succ l ih =>
    intro hl
    have hlt : l < P.depth := hl
    obtain ⟨v, hv, hc⟩ := ih (Nat.le_of_lt hlt)
    have hcube : Cube R v :=
      cube_mono (cube_of_close (href l (Nat.le_of_lt hlt)) hc) (hsafe l (Nat.le_of_lt hlt))
    obtain ⟨v', hv', hcl'⟩ :=
      (Modern.local_contract P emb out ε R δ he hR m hloc).2 ⟨l, hlt⟩ v hcube
    refine ⟨replaceIn (r (l + 1)) v', ?_, ?_⟩
    · simp only [normalizedRun, dif_pos hlt]
      rw [hv, hv']
      exact normalizedRun_replaceInScaled_pack (BOSCode.q m) (r (l + 1)) v'
    · have hb : 0 ≤ δ * errorFactor P l := mul_nonneg hδ (errorFactor_nonneg P l)
      have h1 := close_trans hcl' (step_close (P.op ⟨l, hlt⟩) v _ _ hb hc)
      have h2 := normalizedRun_replaceIn_close (r (l + 1))
        (add_nonneg hδ (mul_nonneg (stepLip_nonneg _) hb)) h1
      simp only [replacedRun, errorFactor, dif_pos hlt]
      refine close_mono h2 (le_of_eq ?_)
      ring

/-- One parameter `m` serves a finite cost bound and a finite readout bound. -/
theorem normalizedRun_choose_scale (d : ℕ) (ε R C δ e : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hδ : 0 < δ) (he : 0 < e) :
    ∃ m : ℕ, C * BOSCode.q m ≤ δ ∧ AnchorSimulation.rhoError d ε (BOSCode.q m) R * R ≤ e := by
  let B := AnchorSimulation.rhoError d ε 1 R * R
  have hB : 0 ≤ B := mul_nonneg (AnchorSimulation.rhoError_nonneg _ _ _ _) hR
  obtain ⟨m, hm⟩ := exists_nat_gt (C / δ + B / e)
  have hN : C / δ + B / e < Hardy.N m := by
    unfold Hardy.N
    linarith
  have hC' : C < δ * Hardy.N m := by
    have hh : C / δ < Hardy.N m := by linarith [div_nonneg hB he.le]
    have hh' := (div_lt_iff₀ hδ).mp hh
    linarith
  have hB' : B < e * Hardy.N m := by
    have hh : B / e < Hardy.N m := by linarith [div_nonneg hC hδ.le]
    have hh' := (div_lt_iff₀ he).mp hh
    linarith
  refine ⟨m, ?_, ?_⟩
  · unfold BOSCode.q
    rw [mul_one_div]
    exact (div_le_iff₀ (Hardy.N_pos m)).2 hC'.le
  · have hq : 0 ≤ BOSCode.q m := (BOSCode.q_pos m).le
    have hq1 := BOSCode.q_le_one m
    have hsq : BOSCode.q m ^ 2 ≤ BOSCode.q m := by
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hq1)]
    rw [ProgramSimulation.rhoError_scale]
    have hh : BOSCode.q m * B ≤ e := by
      unfold BOSCode.q
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ (Hardy.N_pos m)).2 hB'.le
    calc
      BOSCode.q m ^ 2 * AnchorSimulation.rhoError d ε 1 R * R = BOSCode.q m ^ 2 * B := by
        dsimp [B]; ring
      _ ≤ BOSCode.q m * B := mul_le_mul_of_nonneg_right hsq hB
      _ ≤ e := hh

/-- One parameter `m` of the normalized profile serves a finite family of programs, all inputs and
all bounded replacements: all states and all logits are `η`-close to the reference ones. -/
theorem normalizedRun_close {T : Type} [Finite T] {A O : Type} [Finite A] {d : ℕ}
    (P : T → Program d) (emb : A → Work d) (out : O → Fin d) (R₀ ε : ℝ) (he : 0 < ε) {η : ℝ}
    (hη : 0 < η) :
    ∃ m : ℕ, ∀ h (r : Replacement d), (∀ l i c x, r l i c = some x → |x| ≤ R₀) → ∀ s : ℕ → A,
      (∀ l ≤ (P h).depth, ∀ i c,
        |workingValue m (normalizedRun (P h) emb out ε he m r s l i) c -
          replacedRun (P h) r (fun i => emb (s i)) l i c| ≤ η) ∧
      ∀ i b, |(Modern.modernStack (P h) emb out ε he m).readout
          (normalizedRun (P h) emb out ε he m r s (P h).depth i) b -
        replacedRun (P h) r (fun i => emb (s i)) (P h).depth i (out b)| ≤ η := by
  obtain ⟨Remb, hRemb⟩ : ∃ Remb : ℝ, ∀ a j, |emb a j| ≤ Remb := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun p : A × Fin d => |emb p.1 p.2|)).bddAbove
    exact ⟨B, fun a j => hB ⟨(a, j), rfl⟩⟩
  set R₁ : ℝ := |R₀| + |Remb| with hR₁def
  have hR₁ : 0 ≤ R₁ := by positivity
  obtain ⟨Rf, hRf⟩ : ∃ Rf : ℝ, ∀ h, programCube (P h) R₁ ≤ Rf := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun h => programCube (P h) R₁)).bddAbove
    exact ⟨B, fun h => hB ⟨h, rfl⟩⟩
  obtain ⟨Ef, hEf⟩ : ∃ Ef : ℝ, ∀ h, errorFactor (P h) (P h).depth ≤ Ef := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun h => errorFactor (P h) (P h).depth)).bddAbove
    exact ⟨B, fun h => hB ⟨h, rfl⟩⟩
  set R : ℝ := |Rf| + 1 with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, ∀ h, Modern.totalLocalCost (P h) ε R ≤ Cf := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun h => Modern.totalLocalCost (P h) ε R)).bddAbove
    exact ⟨B, fun h => hB ⟨h, rfl⟩⟩
  set τ : ℝ := min (η / 2) 1 with hτ
  have hτpos : 0 < τ := lt_min (by positivity) one_pos
  set δ : ℝ := τ / (|Ef| + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm1, hm2⟩ := normalizedRun_choose_scale d ε R |Cf| δ (η / 2) hR (abs_nonneg _) hδ
    (by positivity)
  refine ⟨m, fun h r hr s => ?_⟩
  have hr₁ : ∀ l i c x, r l i c = some x → |x| ≤ R₁ := fun l i c x hx =>
    (hr l i c x hx).trans (by linarith [le_abs_self R₀, abs_nonneg Remb])
  have hu : Cube R₁ (fun i => emb (s i)) := fun i j =>
    (hRemb (s i) j).trans (by linarith [le_abs_self Remb, abs_nonneg R₀])
  have href : ∀ l ≤ (P h).depth, Cube |Rf| (replacedRun (P h) r (fun i => emb (s i)) l) :=
    fun l hl => cube_mono (normalizedRun_replacedRun_cube (P h) r R₁ hR₁ hr₁ _ hu l hl)
      ((hRf h).trans (le_abs_self Rf))
  have hef : ∀ l ≤ (P h).depth, δ * errorFactor (P h) l ≤ τ := by
    intro l hl
    have h1 : errorFactor (P h) l ≤ |Ef| + 1 :=
      ((errorFactor_mono (P h) hl).trans (hEf h)).trans (by linarith [le_abs_self Ef])
    calc δ * errorFactor (P h) l ≤ δ * (|Ef| + 1) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = τ := by rw [hδdef]; field_simp
  have hsafe : ∀ l ≤ (P h).depth, |Rf| + δ * errorFactor (P h) l ≤ R := fun l hl => by
    have := hef l hl
    have h2 : τ ≤ 1 := min_le_right _ _
    rw [hRdef]; linarith
  have hloc : ∀ l : Fin (P h).depth,
      ProgramSimulation.stepCost (Transport.toOp ((P h).op l)) ε R * BOSCode.q m ≤ δ := by
    intro l
    have h1 : ProgramSimulation.stepCost (Transport.toOp ((P h).op l)) ε R ≤ |Cf| :=
      (Finset.single_le_sum (fun j _ => ProgramSimulation.stepCost_nonneg
        (Transport.toOp ((P h).op j)) ε R hR) (Finset.mem_univ l)).trans
        ((hCf h).trans (le_abs_self Cf))
    exact (mul_le_mul_of_nonneg_right h1 (BOSCode.q_pos m).le).trans hm1
  have haux := normalizedRun_close_aux (P h) emb out ε he m r s R |Rf| δ hδ.le hR hloc href hsafe
  have hτη : τ ≤ η / 2 := min_le_left _ _
  constructor
  · intro l hl i c
    obtain ⟨v, hv, hc⟩ := haux l hl
    rw [hv]
    have hw : workingValue m (mapStream (Modern.modernStack (P h) emb out ε he m).encode v i) c =
        v i c := by
      change AnchorSimulation.pack (BOSCode.q m) (v i) c.succ / BOSCode.q m = v i c
      rw [AnchorSimulation.pack_succ]
      field_simp [(BOSCode.q_pos m).ne']
    rw [hw]
    exact (hc i c).trans ((hef l hl).trans (by linarith))
  · intro i b
    obtain ⟨v, hv, hc⟩ := haux _ le_rfl
    rw [hv]
    have hcube : Cube R v :=
      cube_mono (cube_of_close (href _ le_rfl) hc) (hsafe _ le_rfl)
    have h1 := Modern.numeric_readout_error (P h) emb out ε R he hR m (v i) (hcube i) b
    have h2 := (hc i (out b)).trans (hef _ le_rfl)
    have h3 : |(Modern.modernStack (P h) emb out ε he m).readout
        (mapStream (Modern.modernStack (P h) emb out ε he m).encode v i) b -
          replacedRun (P h) r (fun i => emb (s i)) (P h).depth i (out b)| ≤
        |(Modern.modernStack (P h) emb out ε he m).readout
          ((Modern.modernStack (P h) emb out ε he m).encode (v i)) b - v i (out b)| +
        |v i (out b) - replacedRun (P h) r (fun i => emb (s i)) (P h).depth i (out b)| := by
      exact abs_sub_le _ (v i (out b)) _
    exact h3.trans ((add_le_add (h1.trans hm2) h2).trans (by linarith))

/-! ### Transfer of the risk -/

/-- The logarithm of a probability with the finite value `-B` for a zero probability. -/
def truncLog (B p : ℝ) : ℝ := if 0 < p then Real.log p else -B

/-- Logits close to truncated logarithms of a law give almost the same loss. -/
theorem softmax_log_close {O : Type} [Fintype O] (p z : O → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hs : ∑ y, p y = 1) {B η : ℝ} (hz : ∀ y, |z y - truncLog B (p y)| ≤ η) {y : O}
    (hy : 0 < p y) :
    |-Real.log (Real.exp (z y) / ∑ y', Real.exp (z y')) - -Real.log (p y)| ≤
      2 * η + Fintype.card O * Real.exp (-B) := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hz y)
  have hc : 0 ≤ (Fintype.card O : ℝ) * Real.exp (-B) := by positivity
  have hlow : ∀ y', Real.exp (-η) * p y' ≤ Real.exp (z y') := by
    intro y'
    rcases (hp y').lt_or_eq with hpos | hzero
    · have h1 := (abs_le.mp (hz y')).1
      simp only [truncLog, hpos, if_true] at h1
      have : Real.exp (-η) * p y' = Real.exp (-η + Real.log (p y')) := by
        rw [Real.exp_add, Real.exp_log hpos]
      rw [this]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [← hzero, mul_zero]; exact (Real.exp_pos _).le
  have hupp : ∀ y', Real.exp (z y') ≤ Real.exp η * (p y' + Real.exp (-B)) := by
    intro y'
    rcases (hp y').lt_or_eq with hpos | hzero
    · have h1 := (abs_le.mp (hz y')).2
      simp only [truncLog, hpos, if_true] at h1
      have : Real.exp (Real.log (p y') + η) = p y' * Real.exp η := by
        rw [Real.exp_add, Real.exp_log hpos]
      have h2 : Real.exp (z y') ≤ Real.exp (Real.log (p y') + η) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [this] at h2
      nlinarith [Real.exp_pos η, Real.exp_pos (-B)]
    · have h1 := (abs_le.mp (hz y')).2
      have hn : ¬ (0 < p y') := by rw [← hzero]; exact lt_irrefl _
      simp only [truncLog, hn, if_false] at h1
      have h2 : Real.exp (z y') ≤ Real.exp (-B + η) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add] at h2
      rw [← hzero]
      nlinarith
  set Z := ∑ y', Real.exp (z y') with hZ
  have hZlow : Real.exp (-η) ≤ Z := by
    calc Real.exp (-η) = Real.exp (-η) * ∑ y', p y' := by rw [hs, mul_one]
      _ = ∑ y', Real.exp (-η) * p y' := by rw [Finset.mul_sum]
      _ ≤ Z := Finset.sum_le_sum (fun y' _ => hlow y')
  have hZupp : Z ≤ Real.exp η * (1 + Fintype.card O * Real.exp (-B)) := by
    calc Z ≤ ∑ y', Real.exp η * (p y' + Real.exp (-B)) := Finset.sum_le_sum (fun y' _ => hupp y')
      _ = Real.exp η * (∑ y', p y' + Fintype.card O * Real.exp (-B)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      _ = _ := by rw [hs]
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZlow
  have hlogl : -η ≤ Real.log Z := by
    have := Real.log_le_log (Real.exp_pos _) hZlow
    rwa [Real.log_exp] at this
  have hlogu : Real.log Z ≤ η + Fintype.card O * Real.exp (-B) := by
    have h1 := Real.log_le_log hZpos hZupp
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + (Fintype.card O : ℝ) * Real.exp (-B) by
      positivity)
    linarith
  have hy' := abs_le.mp (hz y)
  simp only [truncLog, hy, if_true] at hy'
  rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  rw [abs_le]
  constructor <;> linarith [hy'.1, hy'.2]

section Transfer
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- The answer probabilities are positive. -/
theorem approx_ansProb_pos (hit y : Bool) : 0 < ansProb hit y := by
  unfold ansProb; split_ifs <;> norm_num

/-- Away from the answers the law after a question does not depend on the value. -/
theorem approx_answerLaw_other {lam : ℝ} (G : Background S) (p : Q × List (TSym S))
    (s c : TypedValue C) {y : LSym S} (hy : ∀ b, y ≠ ansL S b) :
    answerLaw lam G p s c y = (1 - lam) * G.law p s y := by
  rcases y with t | z | b | u
  · rfl
  · rfl
  · exact absurd rfl (hy b)
  · rfl

/-- The law after a question is nonnegative. -/
theorem approx_answerLaw_nonneg {lam : ℝ} (h1 : lam ≤ 1) (h0 : 0 < lam) (G : Background S)
    (p : Q × List (TSym S)) (s c : TypedValue C) (y : LSym S) :
    0 ≤ answerLaw lam G p s c y := by
  by_cases hy : ∃ b, y = ansL S b
  · obtain ⟨b, rfl⟩ := hy
    exact mul_nonneg h0.le (approx_ansProb_pos _ _).le
  · push_neg at hy
    rw [approx_answerLaw_other G p s c hy]
    exact mul_nonneg (by linarith) (G.nonneg _ _ _)

/-- The law after a question is positive on an answer, and elsewhere does not depend on the
value. -/
theorem approx_answerLaw_pos {lam : ℝ} (h0 : 0 < lam) (G : Background S)
    (p : Q × List (TSym S)) (s c c' : TypedValue C) {y : LSym S}
    (hy : 0 < answerLaw lam G p s c' y) : 0 < answerLaw lam G p s c y := by
  by_cases hb : ∃ b, y = ansL S b
  · obtain ⟨b, rfl⟩ := hb
    exact mul_pos h0 (approx_ansProb_pos _ _)
  · push_neg at hb
    rwa [approx_answerLaw_other G p s c hb, ← approx_answerLaw_other G p s c' hb]

/-- The law after a question is a probability law. -/
theorem approx_answerLaw_sum {lam : ℝ} (G : Background S) (p : Q × List (TSym S))
    (s c : TypedValue C) : ∑ y, answerLaw lam G p s c y = 1 := by
  classical
  have hG := G.sum_one p s
  have h0 := G.answers_zero p s
  set f : LSym S → ℝ := fun y => answerLaw lam G p s c y - (1 - lam) * G.law p s y with hf
  have hsub : ({ansL S true, ansL S false} : Finset (LSym S)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hzero : ∀ y ∈ (Finset.univ : Finset (LSym S)), y ∉ ({ansL S true, ansL S false} :
      Finset (LSym S)) → f y = 0 := by
    intro y _ hy
    have hb : ∀ b, y ≠ ansL S b := by
      intro b hyb
      apply hy
      subst hyb
      cases b <;> simp
    simp only [hf, approx_answerLaw_other G p s c hb, sub_self]
  have hpair : ∑ y ∈ ({ansL S true, ansL S false} : Finset (LSym S)), f y = lam := by
    rw [Finset.sum_pair (by simp)]
    have e1 : f (ansL S true) = lam * ansProb (decide (c = s)) true := by
      simp only [hf]; rw [h0]; simp [answerLaw]
    have e2 : f (ansL S false) = lam * ansProb (decide (c = s)) false := by
      simp only [hf]; rw [h0]; simp [answerLaw]
    rw [e1, e2, ← mul_add, ansProb_sum, mul_one]
  have hsum : ∑ y, f y = lam := by
    rw [← Finset.sum_subset hsub hzero]; exact hpair
  calc ∑ y, answerLaw lam G p s c y
      = ∑ y, ((1 - lam) * G.law p s y + f y) := Finset.sum_congr rfl (fun y _ => by simp [hf])
    _ = (1 - lam) * ∑ y, G.law p s y + ∑ y, f y := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 1 := by rw [hG, hsum]; ring

/-- The law of the texts is nonnegative. -/
theorem approx_witnessLaw_nonneg {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (G : Background S) (h : OperationTable S) (ω : WitnessText S M) :
    0 ≤ witnessLaw lam G h ω := by
  unfold witnessLaw
  exact mul_nonneg (by positivity) (approx_answerLaw_nonneg h1 h0 _ _ _ _ _)

/-- A text of positive mass has a positive probability of its token after the question. -/
theorem approx_witnessLaw_pos_answer {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (G : Background S) (h : OperationTable S) (ω : WitnessText S M)
    (hω : 0 < witnessLaw lam G h ω) :
    0 < answerLaw lam G ω.1.1 ⟨ω.1.1.1, ω.2.1⟩ ⟨ω.1.1.1, valueOf h ω.1.1⟩ ω.2.2 := by
  unfold witnessLaw at hω
  by_contra hneg
  have h2 : answerLaw lam G ω.1.1 ⟨ω.1.1.1, ω.2.1⟩ ⟨ω.1.1.1, valueOf h ω.1.1⟩ ω.2.2 = 0 :=
    le_antisymm (not_lt.mp hneg) (approx_answerLaw_nonneg h1 h0 _ _ _ _ _)
  rw [h2, mul_zero] at hω
  exact lt_irrefl _ hω

/-- The length of the string of a text. -/
theorem approx_witnessString_length {M : ℕ} (ω : WitnessText S M) :
    ω.1.1.2.length + 2 ≤ (witnessString ω).length ∧ (witnessString ω).length ≤ M + 3 := by
  have hM : ω.1.1.2.length ≤ M := ((mem_termFin S).mp ω.1.2).2
  unfold witnessString
  split_ifs <;> simp <;> omega

/-- The token after the question. -/
theorem approx_witnessString_get {M : ℕ} (ω : WitnessText S M)
    (hi : ω.1.1.2.length + 1 < (witnessString ω).length) :
    (witnessString ω).get ⟨ω.1.1.2.length + 1, hi⟩ = ω.2.2 := by
  simp [witnessString, List.getElem_append_right]

/-- The texts have no proper prefixes among the texts. -/
theorem approx_witnessString_prefix {M : ℕ} {ω ω' : WitnessText S M}
    (h : witnessString ω' <+: witnessString ω) : witnessString ω' = witnessString ω := by
  unfold witnessString at h
  rw [map_inl_prefix] at h
  obtain ⟨ha, hx, hr⟩ := h
  have hy : ω'.2.2 = ω.2.2 := (List.cons_prefix_cons.mp hr).1
  have hq : quesL S ω'.1.1.1 ω'.2.1 = quesL S ω.1.1.1 ω.2.1 := congrArg Sum.inr hx
  simp only [witnessString, ha, hq, hy]

/-- A probability law on texts that has no text equal to the prefix gives a law on the next
symbol. -/
theorem approx_sum_cylP {Ω Sym : Type*} [Fintype Ω] [Fintype Sym] [DecidableEq Sym]
    (μ : Ω → ℝ) (Y : Ω → List Sym) (x : List Sym) (hx : ∀ ω, Y ω = x → μ ω = 0) :
    ∑ y, cylP μ Y (x ++ [y]) = cylP μ Y x := by
  classical
  unfold cylP cyl
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hp : x <+: Y ω
  · obtain ⟨t, ht⟩ := hp
    rw [if_pos ⟨t, ht⟩]
    cases t with
    | nil =>
      have : Y ω = x := by simpa using ht.symm
      rw [hx ω this]
      simp
    | cons y0 t' =>
      rw [Finset.sum_eq_single y0]
      · rw [if_pos]
        rw [← ht]
        exact ⟨t', by simp⟩
      · intro y _ hy
        rw [if_neg]
        rintro ⟨u, hu⟩
        rw [← ht] at hu
        simp at hu
        exact hy hu.1
      · simp
  · rw [if_neg hp]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [if_neg]
    exact fun h => hp ((List.prefix_append x [y]).trans h)

/-- The conditional law of the tokens of a text of positive mass is a law that charges the actual
token. -/
theorem approx_conditionalLaw_props {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (G : Background S) (ω : WitnessText S M)
    (hω : 0 < witnessLaw lam G (languageTable S) ω) (c : TypedValue C) {i : ℕ}
    (hi : i < (witnessString ω).length) :
    (∀ y, 0 ≤ conditionalLaw lam G ω c i y) ∧ ∑ y, conditionalLaw lam G ω c i y = 1 ∧
      0 < conditionalLaw lam G ω c i ((witnessString ω).get ⟨i, hi⟩) := by
  by_cases hq : i = ω.1.1.2.length + 1
  · simp only [conditionalLaw, if_pos hq]
    refine ⟨fun y => approx_answerLaw_nonneg h1 h0 _ _ _ _ _, approx_answerLaw_sum _ _ _ _, ?_⟩
    subst hq
    rw [approx_witnessString_get ω hi]
    exact approx_answerLaw_pos h0 G _ _ _ _
      (approx_witnessLaw_pos_answer h0 h1 G (languageTable S) ω hω)
  · simp only [conditionalLaw, if_neg hq]
    set μ := witnessLaw (M := M) lam G (languageTable S) with hμ
    have hμnn : ∀ ω', 0 ≤ μ ω' := fun ω' => approx_witnessLaw_nonneg h0 h1 G _ ω'
    set w := witnessString ω with hw
    have hmem : ω ∈ cyl witnessString (w.take i) := by
      simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact List.take_prefix _ _
    have hpos : 0 < cylP μ witnessString (w.take i) := by
      refine lt_of_lt_of_le hω ?_
      exact Finset.single_le_sum (f := μ) (fun _ _ => hμnn _) hmem
    have hx : ∀ ω', witnessString ω' = w.take i → μ ω' = 0 := by
      intro ω' h'
      exfalso
      have h2 : witnessString ω' <+: witnessString ω := by
        rw [h']; exact List.take_prefix _ _
      have h3 := approx_witnessString_prefix h2
      rw [h', ← hw] at h3
      have := congrArg List.length h3
      simp at this
      omega
    refine ⟨fun y => contP_nonneg witnessString hμnn _ _, ?_, ?_⟩
    · unfold contP
      rw [← Finset.sum_div, approx_sum_cylP μ witnessString _ hx]
      exact div_self hpos.ne'
    · unfold contP
      refine div_pos ?_ hpos
      refine lt_of_lt_of_le hω ?_
      refine Finset.single_le_sum (f := μ) (fun _ _ => hμnn _) ?_
      have : w.take i ++ [w.get ⟨i, hi⟩] = w.take (i + 1) := by
        rw [List.take_succ, List.getElem?_eq_getElem hi]; simp
      simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [this]
      exact List.take_prefix _ _

/-- The loss of the table is close to the softmax loss, when the logits are close to the
truncated logarithms of the conditional law. -/
theorem approx_loss_close {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (G : Background S)
    (h : OperationTable S) (ω : WitnessText S M)
    (hω : 0 < witnessLaw lam G (languageTable S) ω) (z : ℕ → LSym S → ℝ) {B η : ℝ}
    (hη : 0 ≤ η)
    (hz : ∀ i < (witnessString ω).length, ∀ y,
      |z i y - truncLog B (conditionalLaw lam G ω ⟨ω.1.1.1, valueOf h ω.1.1⟩ i y)| ≤ η) :
    |softmaxLoss z (witnessString ω) - tokenLoss lam G h ω| ≤
      (M + 3) * (2 * η + Fintype.card (LSym S) * Real.exp (-B)) := by
  have hE : 0 ≤ 2 * η + Fintype.card (LSym S) * Real.exp (-B) := by positivity
  have hterm : ∀ i : Fin (witnessString ω).length,
      |-Real.log (Real.exp (z i ((witnessString ω).get i)) / ∑ y, Real.exp (z i y)) -
        -Real.log (contP (witnessLaw (M := M) lam G h) witnessString
          ((witnessString ω).take i) [(witnessString ω).get i])| ≤
      2 * η + Fintype.card (LSym S) * Real.exp (-B) := by
    intro i
    rw [contP_witnessLaw h0 h1 G h ω hω i.isLt]
    obtain ⟨hp, hs, hy⟩ := approx_conditionalLaw_props h0 h1 G ω hω
      ⟨ω.1.1.1, valueOf h ω.1.1⟩ i.isLt
    exact softmax_log_close (conditionalLaw lam G ω ⟨ω.1.1.1, valueOf h ω.1.1⟩ i) (z i) hp hs
      (hz i i.isLt) hy
  unfold softmaxLoss tokenLoss
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (approx_witnessString_length ω).2) hE

/-- The last value of the natural history of a text. -/
theorem approx_textValues_last {M : ℕ} (h : OperationTable S) (ω : WitnessText S M) :
    (textValues h (fun _ => none) ω).getLast? = some ⟨ω.1.1.1, valueOf h ω.1.1⟩ := by
  obtain ⟨d⟩ := ((mem_termFin S).mp ω.1.2).1
  exact historyValues_root h d

/-- Replacements of the marked representations are bounded. -/
theorem approx_replacement_bound {K : MassCatalog S} {M : ℕ} (W : WitnessProfile K M)
    (D : ℕ → Option (TypedValue C)) (E : ∀ κ, MassDonors K κ) {B : ℝ} (hB : 1 ≤ B)
    (hE : ∀ κ i m, E κ i = some m → (∀ x, 0 ≤ m x) ∧ ∑ x, m x ≤ B) :
    ∀ l i c x, W.replacement D E l i c = some x → |x| ≤ B := by
  intro l i c x hx
  unfold WitnessProfile.replacement at hx
  rcases hrole : W.role c with _ | r
  · simp [hrole] at hx
  · rcases r with ⟨k, v⟩ | ⟨n, k, v⟩ | ⟨κ, j, y⟩
    · simp only [hrole] at hx
      split_ifs at hx with hc
      obtain ⟨c', _, rfl⟩ := Option.map_eq_some_iff.mp hx
      unfold unitCode
      split_ifs <;> simp <;> linarith
    · simp [hrole] at hx
    · simp only [hrole] at hx
      split_ifs at hx with hc
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨hnn, hs⟩ := hE κ _ m hm
      rw [abs_of_nonneg (hnn y)]
      exact (Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ y)).trans hs

/-- The arithmetic of the choice of the truncation level and of the tolerance. -/
theorem approx_bound_arith (g N Sμ cO ε₀ η' : ℝ) (hg : 0 < g) (hN : 0 < N) (hS : 0 ≤ Sμ)
    (hc : 0 ≤ cO) (hε : ε₀ = g / (16 * N * (Sμ + 1) * (cO + 1))) (hη' : 0 < η')
    (h4 : η' ≤ g / (32 * N * (Sμ + 1))) :
    Sμ * (N * (2 * η' + cO * ε₀)) < g / 4 := by
  have hε₀ : 0 < ε₀ := by rw [hε]; positivity
  have hX : 0 ≤ N * (2 * η' + cO * ε₀) := by positivity
  have hP : ε₀ * N * (Sμ + 1) * (cO + 1) = g / 16 := by
    rw [hε]; field_simp; ring
  have hPpos : 0 < ε₀ * N * (Sμ + 1) := by positivity
  have A1 : (Sμ + 1) * N * (2 * η') ≤ g / 16 := by
    have := (le_div_iff₀ (by positivity : 0 < 32 * N * (Sμ + 1))).mp h4
    nlinarith [this]
  have A2 : (Sμ + 1) * N * (cO * ε₀) ≤ g / 16 := by nlinarith [hP, hPpos]
  calc Sμ * (N * (2 * η' + cO * ε₀)) ≤ (Sμ + 1) * (N * (2 * η' + cO * ε₀)) := by nlinarith
    _ = (Sμ + 1) * N * (2 * η') + (Sμ + 1) * N * (cO * ε₀) := by ring
    _ ≤ g / 16 + g / 16 := add_le_add A1 A2
    _ < g / 4 := by linarith

/-- The output coordinates of the reference program hold the truncated logarithms of the
conditional law, where the value of the term is the one reached in the natural or mixed
history. -/
def WitnessProfile.OutputsLogs {K : MassCatalog S} {M : ℕ} (W : WitnessProfile K M) (lam : ℝ)
    (G : Background S) (B : ℝ) : Prop :=
  ∀ h D (ω : WitnessText S M), ConsistentDonors S D ω.1.1.2 → ∀ c,
    (textValues h D ω).getLast? = some c → ∀ i < (witnessString ω).length, ∀ y,
      W.textRun h D ω W.depth i (W.output y) = truncLog B (conditionalLaw lam G ω c i y)

/-- Item 3 for every exact profile whose output holds the logarithms truncated at a sufficiently
low level. -/
theorem approximated_of_exact {M : ℕ} (hM : ∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)),
    (useTerm S f a).length ≤ M) (K : MassCatalog S) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (G : Background S) :
    ∃ B : ℝ, ∀ W : WitnessProfile K M, W.IsExact → W.OutputsLogs lam G B →
      ∀ (ε : ℝ) (he : 0 < ε) (β η : ℝ), 0 < η →
        ∃ m : ℕ, W.IsApproximated lam G ε he m β η := by
  classical
  have hμnn : ∀ ω : WitnessText S M, 0 ≤ witnessLaw lam G (languageTable S) ω :=
    fun ω => approx_witnessLaw_nonneg h0 h1 G _ ω
  set Sμ : ℝ := ∑ ω : WitnessText S M, witnessLaw lam G (languageTable S) ω with hSμ
  have hSμ0 : 0 ≤ Sμ := Finset.sum_nonneg (fun ω _ => hμnn ω)
  obtain ⟨g, hg, hgap⟩ : ∃ g : ℝ, 0 < g ∧ ((∃ h, h ≠ languageTable S) → g = riskGap S M lam G) := by
    by_cases hex : ∃ h, h ≠ languageTable S
    · obtain ⟨h1', hh1⟩ := hex
      exact ⟨riskGap S M lam G, (risk_gap hM h0 h1 G h1' hh1).1, fun _ => rfl⟩
    · exact ⟨1, one_pos, fun h => absurd h hex⟩
  set N : ℝ := (M : ℝ) + 3 with hN
  have hNpos : 0 < N := by positivity
  set cO : ℝ := (Fintype.card (LSym S) : ℝ) with hcO
  have hcO0 : 0 ≤ cO := by positivity
  set ε₀ : ℝ := g / (16 * N * (Sμ + 1) * (cO + 1)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨-Real.log ε₀, ?_⟩
  intro W hW hOL ε he β η hη
  have hexp : Real.exp (-(-Real.log ε₀)) = ε₀ := by rw [neg_neg, Real.exp_log hε₀]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set η' : ℝ := min (min η (1 / 4)) (min (Real.log 3 / 4) (g / (32 * N * (Sμ + 1)))) with hη'def
  have hη' : 0 < η' :=
    lt_min (lt_min hη (by norm_num)) (lt_min (by positivity) (by positivity))
  have hη'1 : η' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη'2 : η' ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη'3 : η' ≤ Real.log 3 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'4 : η' ≤ g / (32 * N * (Sμ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, hm⟩ := normalizedRun_close (fun h => W.program h) W.embedding W.output (max 1 β) ε he
    hη'
  have hrepT : ∀ D : ℕ → Option (TypedValue C), ∀ l i c x,
      W.replacement D (fun _ _ => none) l i c = some x → |x| ≤ max 1 β :=
    fun D => approx_replacement_bound W D _ (le_max_left _ _) (fun κ i m hm => by simp at hm)
  have hsm : ∀ h D (ω : WitnessText S M), ∀ l ≤ W.depth, ∀ i c,
      |workingValue m (W.normalizedTextRun h ε he m D ω l i) c - W.textRun h D ω l i c| ≤ η' :=
    fun h D ω l hl i c =>
      (hm h (W.replacement D (fun _ _ => none)) (hrepT D) (WitnessProfile.textInput K ω)).1 l hl i c
  have hss : ∀ h (E : ∀ κ, MassDonors K κ), (∀ κ, (E κ).IsBounded β) → ∀ z,
      ∀ l ≤ W.depth, ∀ i c,
        |workingValue m (W.normalizedSignRun h ε he m E z l i) c - W.signRun h E z l i c| ≤ η' := by
    intro h E hE z l hl i c
    exact (hm h (W.replacement (fun _ => none) E)
      (approx_replacement_bound W _ E (le_max_left _ _)
        (fun κ i m hm' => ⟨((hE κ) i m hm').1, ((hE κ) i m hm').2.trans (le_max_right _ _)⟩))
      (WitnessProfile.signInput K z)).1 l hl i c
  have hz : ∀ (h : OperationTable S) (ω : WitnessText S M), ∀ i < (witnessString ω).length, ∀ y,
      |W.normalizedLogits h ε he m (fun _ => none) ω i y -
        truncLog (-Real.log ε₀) (conditionalLaw lam G ω ⟨ω.1.1.1, valueOf h ω.1.1⟩ i y)| ≤ η' := by
    intro h ω i hi y
    have h2 := (hm h (W.replacement (fun _ => none) (fun _ _ => none)) (hrepT _)
      (WitnessProfile.textInput K ω)).2 i y
    have h3 := hOL h (fun _ => none) ω (by intro k x c _ hc; simp at hc) _
      (approx_textValues_last h ω) i hi y
    rw [← h3]
    exact h2
  have hrisk : ∀ h, |W.normalizedRisk lam G ε he m h - tableRisk M lam G h| ≤
      Sμ * (N * (2 * η' + cO * ε₀)) := by
    intro h
    unfold WitnessProfile.normalizedRisk tableRisk
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ω : WitnessText S M, |witnessLaw lam G (languageTable S) ω * W.normalizedLoss ε he m h ω -
          witnessLaw lam G (languageTable S) ω * tokenLoss lam G h ω|
        ≤ ∑ ω : WitnessText S M, witnessLaw lam G (languageTable S) ω *
            (N * (2 * η' + cO * ε₀)) := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hμnn ω)]
          rcases (hμnn ω).lt_or_eq with hpos | hzero
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have := approx_loss_close h0 h1 G h ω hpos
              (W.normalizedLogits h ε he m (fun _ => none) ω) (B := -Real.log ε₀) hη'.le (hz h ω)
            rw [hexp] at this
            exact this
          · rw [← hzero]; simp
      _ = Sμ * (N * (2 * η' + cO * ε₀)) := by rw [← Finset.sum_mul]
  have hbound : Sμ * (N * (2 * η' + cO * ε₀)) < g / 4 :=
    approx_bound_arith g N Sμ cO ε₀ η' hg hNpos hSμ0 hcO0 hε₀def hη' hη'4
  have hriskc : (∃ h, h ≠ languageTable S) → ∀ h,
      |W.normalizedRisk lam G ε he m h - tableRisk M lam G h| < riskGap S M lam G / 4 := by
    intro hex h
    rw [← hgap hex]
    exact (hrisk h).trans_lt hbound
  refine ⟨m, ?_, ?_, hriskc, ?_, ?_, ?_⟩
  · intro h D ω _ l hl i c
    exact (hsm h D ω l hl i c).trans hη'1
  · intro h E hE z l hl i c
    exact (hss h E hE z l hl i c).trans hη'1
  · apply eventually_selects_of_gap
    intro h hh
    have hex : ∃ h, h ≠ languageTable S := ⟨h, hh⟩
    have e1 := abs_lt.mp (hriskc hex h)
    have e2 := abs_lt.mp (hriskc hex (languageTable S))
    have e3 := (risk_gap hM h0 h1 G h hh).2
    have e4 := (risk_gap hM h0 h1 G h hh).1
    show W.normalizedRisk lam G ε he m (languageTable S) < W.normalizedRisk lam G ε he m h
    linarith only [e1.1, e1.2, e2.1, e2.2, e3, e4]
  · intro h D ω hcons k c hk l hl1 hl2 v
    have h1' := hsm h D ω l hl2 ((k : ℕ) + 1) (W.coord (.value k v))
    have h2' := hW.values h D ω hcons k c hk l hl1 hl2 v
    rw [h2'] at h1'
    unfold unitCode at h1'
    rw [abs_le] at h1'
    by_cases hvc : v = c
    · rw [if_pos hvc] at h1'
      refine iff_of_true ?_ hvc
      linarith only [h1'.1, hη'2]
    · rw [if_neg hvc] at h1'
      refine iff_of_false ?_ hvc
      rw [not_lt]
      linarith only [h1'.2, hη'2]
  · intro h D ω hcons c hlast
    have hlen := (approx_witnessString_length ω).1
    have hi : ω.1.1.2.length + 1 < (witnessString ω).length := by omega
    have hzc : ∀ b : Bool, |W.normalizedLogits h ε he m D ω (ω.1.1.2.length + 1) (ansL S b) -
        Real.log (lam * ansProb (decide (c = ⟨ω.1.1.1, ω.2.1⟩)) b)| ≤ η' := by
      intro b
      have h2 := (hm h (W.replacement D (fun _ _ => none)) (hrepT D) (WitnessProfile.textInput K ω)).2
        (ω.1.1.2.length + 1) (ansL S b)
      have h3 := hOL h D ω hcons c hlast (ω.1.1.2.length + 1) hi (ansL S b)
      have h4 : truncLog (-Real.log ε₀) (conditionalLaw lam G ω c (ω.1.1.2.length + 1) (ansL S b)) =
          Real.log (lam * ansProb (decide (c = ⟨ω.1.1.1, ω.2.1⟩)) b) := by
        unfold conditionalLaw truncLog
        rw [if_pos rfl]
        show (if 0 < lam * ansProb (decide (c = ⟨ω.1.1.1, ω.2.1⟩)) b then _ else _) = _
        rw [if_pos (mul_pos h0 (approx_ansProb_pos _ _))]
        rfl
      rw [← h4, ← h3]
      exact h2
    have hyes := abs_le.mp (hzc true)
    have hno := abs_le.mp (hzc false)
    have e1 : ansProb true true = 3 / 4 := by simp [ansProb]
    have e2 : ansProb true false = 1 / 4 := by simp [ansProb]
    have e3 : ansProb false true = 1 / 4 := by simp [ansProb]
    have e4 : ansProb false false = 3 / 4 := by simp [ansProb]
    have hlog : Real.log (lam * (3 / 4)) = Real.log 3 + Real.log (lam * (1 / 4)) := by
      rw [show lam * (3 / 4) = 3 * (lam * (1 / 4)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    by_cases hc : c = ⟨ω.1.1.1, ω.2.1⟩
    · rw [decide_eq_true hc, e1] at hyes
      rw [decide_eq_true hc, e2] at hno
      refine iff_of_true ?_ hc
      linarith only [hyes.1, hno.2, hlog, hη'3, hlog3]
    · rw [decide_eq_false hc, e3] at hyes
      rw [decide_eq_false hc, e4] at hno
      refine iff_of_false ?_ hc
      rw [not_lt]
      linarith only [hyes.2, hno.1, hlog, hη'3, hlog3]

end Transfer

end
end LTIntRelease.LTInt.Ch8
