/- Chapter 2, Section 2.17: lemmas for Proposition 236 (language of the full signature): a name of a
type and the term of the result of a constructor of the same type are interchangeable inside the terms
at any depth. -/
import LTIntRelease.Chapter02.Section17.Lemmas.Terms

namespace LTIntRelease.LTInt.Ch2
open P01R Finset
noncomputable section

section Factor
variable {α : Type*} (ar : α → ℕ)

/-- A term occurring inside a concatenation of terms lies inside one of the terms: if the
concatenation of the list `L` of terms is `x ++ s ++ y` with a term `s`, there is a term `t` of `L`
that is `x' ++ s ++ y'`, and `x`, `y` are the parts of the concatenation before and after it. -/
theorem flatten_factor : ∀ (L : List (List α)), (∀ t ∈ L, IsTerm ar t) → ∀ (x s y : List α),
    IsTerm ar s → L.flatten = x ++ s ++ y →
    ∃ (L1 : List (List α)) (t : List α) (L2 : List (List α)) (x' y' : List α),
      L = L1 ++ t :: L2 ∧ t = x' ++ s ++ y' ∧ x = L1.flatten ++ x' ∧ y = y' ++ L2.flatten
  | [], _, x, s, y, hs, h => by
    exfalso
    have h' : x ++ s ++ y = [] := h.symm
    exact IsTerm.ne_nil ar hs (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h').1).2
  | t0 :: L, hL, x, s, y, hs, h => by
    have ht0 : IsTerm ar t0 := hL t0 (by simp)
    have hL' : ∀ t ∈ L, IsTerm ar t := fun t ht => hL t (by simp [ht])
    rw [List.flatten_cons, List.append_assoc] at h
    have key : ∀ as, x = t0 ++ as → L.flatten = as ++ s ++ y →
        ∃ (L1 : List (List α)) (t : List α) (L2 : List (List α)) (x' y' : List α),
          t0 :: L = L1 ++ t :: L2 ∧ t = x' ++ s ++ y' ∧ x = L1.flatten ++ x' ∧
            y = y' ++ L2.flatten := by
      intro as hx hfl
      obtain ⟨L1, t, L2, x', y', hLe, ht, hxx, hyy⟩ := flatten_factor L hL' as s y hs hfl
      refine ⟨t0 :: L1, t, L2, x', y', by simp [hLe], ht, ?_, hyy⟩
      rw [hx, hxx]
      simp
    rcases List.append_eq_append_iff.mp h with ⟨as, hx, hfl⟩ | ⟨cs, ht0e, hsy⟩
    · exact key as hx (by simp [hfl])
    · by_cases hcs : cs = []
      · subst hcs
        refine key [] (by simp [ht0e]) ?_
        simpa using hsy.symm
      · rcases List.append_eq_append_iff.mp hsy with ⟨a', hcs', hy⟩ | ⟨c', hs', hfl⟩
        · refine ⟨[], t0, L, x, a', by simp, ?_, by simp, hy⟩
          rw [ht0e, hcs', List.append_assoc]
        · have hw_s := term_weight ar hs
          have hw_t0 := term_weight ar ht0
          have hcs1 : 1 ≤ wt ar cs := hw_s.2 cs c' hs'.symm hcs
          by_cases hx : x = []
          · subst hx
            have hc'0 : c' = [] := by
              by_contra hc'
              have hpre := wt_prefix_flatten ar (L := L)
                (fun t ht => term_weight ar (hL' t ht)) c' y hfl.symm hc'
              have e1 : wt ar t0 = wt ar cs := by simp [ht0e]
              have e2 : wt ar s = wt ar cs + wt ar c' := by rw [hs', wt_append]
              have e3 := hw_t0.1
              have e4 := hw_s.1
              omega
            subst hc'0
            refine ⟨[], t0, L, [], [], by simp, ?_, by simp, ?_⟩
            · simp [ht0e, hs']
            · simp [hfl]
          · exfalso
            have hxpre : 1 ≤ wt ar x := hw_t0.2 x cs ht0e.symm hx
            have e1 : wt ar t0 = wt ar x + wt ar cs := by rw [ht0e, wt_append]
            have e3 := hw_t0.1
            omega

end Factor

section Replace
variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)

theorem set_append_cons {β : Type*} (L1 L2 : List β) (t u : β) :
    (L1 ++ t :: L2).set L1.length u = L1 ++ u :: L2 := by
  induction L1 with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem ofFn_update {β : Type*} {n : ℕ} (ts : Fin n → β) (j : Fin n) (u : β) :
    List.ofFn (Function.update ts j u) = (List.ofFn ts).set j.1 u := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases hk : j.1 = k
    · subst hk
      simp
    · simp [Function.update_apply, hk, Ne.symm hk, Fin.ext_iff]

/-- If a term `s` of type `q` stands inside a term `w`, the string in which `s` is replaced by any other
term `s'` of type `q` is a term of the same type as `w`. -/
theorem td_replace {q : Q} {s s' : List (TSym S)} (ds : TD S q s) (ds' : TD S q s') {q' : Q}
    {w : List (TSym S)} (d : TD S q' w) :
    ∀ (x y : List (TSym S)), w = x ++ s ++ y → Nonempty (TD S q' (x ++ s' ++ y)) := by
  induction d with
  | name r a =>
    intro x y h
    have hs : IsTerm (tsAr S) s := TD.isTerm S ds
    have hne : s ≠ [] := IsTerm.ne_nil _ hs
    have hpos : 0 < s.length := Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    have hlen := congrArg List.length h
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    subst hy
    simp only [List.nil_append, List.append_nil] at h
    subst h
    have hq : q = r := td_type_unique S ds (TD.name r a)
    rw [← hq]
    simpa using (⟨ds'⟩ : Nonempty (TD S q s'))
  | op r f ts dts ih =>
    intro x y h
    have hts : ∀ t ∈ List.ofFn ts, IsTerm (tsAr S) t := by
      intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact TD.isTerm S (dts i)
    have hs : IsTerm (tsAr S) s := TD.isTerm S ds
    have hw : IsTerm (tsAr S) ((List.ofFn ts).flatten ++ [Sum.inr ⟨r, f⟩]) :=
      TD.isTerm S (TD.op r f ts dts)
    rcases List.eq_nil_or_concat y with hy | ⟨y1, z, hy⟩
    · subst hy
      have hx : x = [] := term_not_proper_suffix (tsAr S) hw hs (by simpa using h)
      subst hx
      simp only [List.nil_append, List.append_nil] at h
      subst h
      have hq : q = r := td_type_unique S ds (TD.op r f ts dts)
      rw [← hq]
      simpa using (⟨ds'⟩ : Nonempty (TD S q s'))
    · rw [List.concat_eq_append] at hy
      subst hy
      have h' : (List.ofFn ts).flatten ++ [Sum.inr ⟨r, f⟩] = (x ++ s ++ y1) ++ [z] := by
        rw [h]
        simp
      obtain ⟨h1, h2⟩ := List.append_inj' h' (by simp)
      have hz : z = Sum.inr ⟨r, f⟩ := by simpa using h2.symm
      subst hz
      obtain ⟨L1, t, L2, x', y', hLe, ht, hxx, hyy⟩ :=
        flatten_factor (tsAr S) (List.ofFn ts) hts x s y1 hs h1
      have hlenL : (List.ofFn ts).length = L1.length + 1 + L2.length := by
        rw [hLe]
        simp only [List.length_append, List.length_cons]
        omega
      have hlen2 : (List.ofFn ts).length = S.arity f := List.length_ofFn
      have hjlt : L1.length < S.arity f := by omega
      have htj : ts ⟨L1.length, hjlt⟩ = t := by
        have h3 : (List.ofFn ts)[L1.length]'(by rw [hlen2]; exact hjlt) =
            (L1 ++ t :: L2)[L1.length]'(by simp) := List.getElem_of_eq hLe _
        rw [List.getElem_ofFn] at h3
        simpa using h3
      have hupd : ∀ u, List.ofFn (Function.update ts ⟨L1.length, hjlt⟩ u) = L1 ++ u :: L2 := by
        intro u
        rw [ofFn_update, hLe]
        exact set_append_cons L1 L2 t u
      obtain ⟨v⟩ := ih ⟨L1.length, hjlt⟩ x' y' (htj.trans ht)
      have hnew := subst_term S f ⟨L1.length, hjlt⟩ (x' ++ s' ++ y') v ts (fun k _ => dts k)
      rw [hupd (x' ++ s' ++ y')] at hnew
      have e : (L1 ++ (x' ++ s' ++ y') :: L2).flatten ++ [Sum.inr ⟨r, f⟩] =
          x ++ s' ++ (y1 ++ [Sum.inr ⟨r, f⟩]) := by
        simp [List.flatten_append, hxx, hyy]
      rw [e] at hnew
      exact ⟨hnew⟩

/-- A name `n_b` of a type `q` and the term `use_f(a)` of the result of a constructor of the type `q` are
interchangeable inside the terms at any depth: the string with the name at a place is a term of a type
exactly if the string with the use term at this place is. -/
theorem name_use_equiv {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (b : C q) (q' : Q)
    (x y : List (TSym S)) :
    Nonempty (TD S q' (x ++ [Sum.inl ⟨q, b⟩] ++ y)) ↔
      Nonempty (TD S q' (x ++ useTerm S f a ++ y)) := by
  constructor
  · rintro ⟨d⟩
    exact td_replace S (TD.name q b) (useTD S f a) d x y rfl
  · rintro ⟨d⟩
    exact td_replace S (useTD S f a) (TD.name q b) d x y rfl

end Replace

end

end LTIntRelease.LTInt.Ch2
