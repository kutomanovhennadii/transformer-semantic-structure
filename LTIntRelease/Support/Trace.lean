/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Architecture

namespace LTIntRelease
open scoped BigOperators

def TraceAll {T : Type} (P : List T → T → Prop) :
    List T → List T → Prop
  | _, [] => True
  | pre, t::ts => P pre t ∧ TraceAll P (pre++[t]) ts

def Follows {T : Type} (p : Predictor T) (pre ys : List T) : Prop :=
  TraceAll (fun s t => p s = t) pre ys

def generate {T : Type} (p : Predictor T) :
    Nat → List T → List T
  | 0, _ => []
  | n+1, s => p s :: generate p n (s++[p s])

theorem generate_eq_iff {T : Type} (p : Predictor T)
    (s ys : List T) :
    generate p ys.length s = ys ↔ Follows p s ys := by
  induction ys generalizing s with
  | nil => simp [generate, Follows, TraceAll]
  | cons t ts ih =>
    simp only [List.length_cons, generate, List.cons.injEq, Follows, TraceAll]
    constructor
    · rintro ⟨ht, hts⟩
      refine ⟨ht, ?_⟩
      rw [← ht]
      exact (ih _).mp hts
    · rintro ⟨ht, hts⟩
      refine ⟨ht, ?_⟩
      rw [ht]
      exact (ih _).mpr hts

-- The reference trace contains a finite EOS; stop is an external
-- predicate of the terminal token, not an arbitrary separator in the input.
def ValidEnd {T : Type} (stop : T → Bool) : List T → Prop
  | [] => False
  | [t] => stop t = true
  | t::u::ts => stop t = false ∧ ValidEnd stop (u::ts)

def runUntil {T : Type} (p : Predictor T) (stop : T → Bool) :
    Nat → List T → Option (List T)
  | 0, _ => none
  | n+1, s =>
    let t := p s
    if stop t then some [t]
    else (runUntil p stop n (s++[t])).map (fun tail => t::tail)

theorem runUntil_of_follows {T : Type} (p : Predictor T)
    (stop : T → Bool) (s ys : List T)
    (hv : ValidEnd stop ys) (hf : Follows p s ys) :
    runUntil p stop ys.length s = some ys := by
  induction ys generalizing s with
  | nil => simp [ValidEnd] at hv
  | cons t ts ih =>
    have ht : p s = t := hf.1
    cases ts with
    | nil =>
      have hstop : stop t = true := hv
      simp [runUntil, ht, hstop]
    | cons u us =>
      have htail : Follows p (s++[t]) (u::us) := hf.2
      have hstop : stop t = false := hv.1
      have hr := ih (s++[t]) hv.2 htail
      simp only [List.length_cons] at hr
      rw [List.length_cons, runUntil]
      simp [ht, hstop, hr]

-- Contract of the converse direction for arbitrary fuel.
-- To be proved by induction on fuel before S2 is closed.
def RunSoundness : Prop :=
  ∀ (T : Type) (p : Predictor T) (stop : T → Bool)
    (fuel : Nat) (s ys : List T),
    runUntil p stop fuel s = some ys →
    Follows p s ys ∧ ValidEnd stop ys

def A2On {T : Type} (ideal eff : Predictor T)
    (e : List T → ℝ) (τ : ℝ) (s ys : List T) : Prop :=
  TraceAll (fun x _ => (eff x ≠ ideal x ↔ e x > τ^2)) s ys

def Within {T : Type} (e : List T → ℝ) (τ : ℝ)
    (s ys : List T) : Prop :=
  TraceAll (fun x _ => e x ≤ τ^2) s ys

theorem follows_iff_within {T : Type} (ideal eff : Predictor T)
    (e : List T → ℝ) (τ : ℝ) (s ys : List T)
    (hi : Follows ideal s ys) (ha : A2On ideal eff e τ s ys) :
    Follows eff s ys ↔ Within e τ s ys := by
  induction ys generalizing s with
  | nil => simp [Follows, Within, TraceAll]
  | cons t ts ih =>
    have ht : ideal s = t := hi.1
    have hstep : eff s = t ↔ e s ≤ τ^2 := by
      rw [← ht]
      constructor
      · intro he
        exact le_of_not_gt (fun hgt => (ha.1.mpr hgt) he)
      · intro hb
        by_contra hn
        exact (not_lt_of_ge hb) (ha.1.mp hn)
    change (eff s = t ∧ Follows eff (s++[t]) ts) ↔
      (e s ≤ τ^2 ∧ Within e τ (s++[t]) ts)
    rw [hstep, ih (s++[t]) hi.2 ha.2]

noncomputable def traceMax {T : Type} (e : List T → ℝ) :
    List T → List T → ℝ
  | _, [] => 0
  | s, t::ts => max (e s) (traceMax e (s++[t]) ts)

theorem traceMax_le_iff {T : Type} (e : List T → ℝ)
    (τ : ℝ) (s ys : List T) :
    traceMax e s ys ≤ τ^2 ↔ Within e τ s ys := by
  induction ys generalizing s with
  | nil => simp [traceMax, Within, TraceAll, sq_nonneg]
  | cons t ts ih =>
    change max (e s) (traceMax e (s++[t]) ts) ≤ τ^2 ↔
      (e s ≤ τ^2 ∧ Within e τ (s++[t]) ts)
    rw [max_le_iff, ih]

theorem exact_fixed_length_iff {T : Type} (ideal eff : Predictor T)
    (e : List T → ℝ) (τ : ℝ) (s ys : List T)
    (hi : Follows ideal s ys) (ha : A2On ideal eff e τ s ys) :
    generate eff ys.length s = ys ↔ traceMax e s ys ≤ τ^2 := by
  rw [generate_eq_iff, follows_iff_within ideal eff e τ s ys hi ha,
      traceMax_le_iff]

-- The maximum over an empty output is =0; the paper considers a nonempty one.
-- For genuine squared errors the maximum is attained on the trace.
def prefixes {T : Type} : List T → List T → List (List T)
  | _, [] => []
  | s, t::ts => s :: prefixes (s++[t]) ts

def MaxAttained : Prop :=
  ∀ (T : Type) (e : List T → ℝ) (s ys : List T),
    ys ≠ [] → (∀ x, 0 ≤ e x) →
    ∃ x ∈ prefixes s ys, traceMax e s ys = e x

theorem boundary_not_strict (τ : ℝ) :
    τ^2 ≤ τ^2 ∧ ¬ τ^2 < τ^2 := by simp

-- M-136: an abstract finite weighted ensemble of inputs.
-- w is the mass of an input; for a probability, separately 0≤w and ∑w=1.
noncomputable def mass {I : Type} [Fintype I] (w : I → ℝ)
    (P : I → Prop) : ℝ := by
  classical
  exact ∑ i, if P i then w i else 0

theorem mass_le_partition {I : Type} [Fintype I]
    (w f : I → ℝ) (b : ℝ) :
    mass w (fun i => f i ≤ b) =
      mass w (fun i => f i < b) + mass w (fun i => f i = b) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (f i) b with h | h | h
  · simp [h, h.le, ne_of_lt h]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, ne_of_gt h]

theorem strict_mass_of_zero_boundary {I : Type} [Fintype I]
    (w f : I → ℝ) (b : ℝ)
    (h : mass w (fun i => f i = b) = 0) :
    mass w (fun i => f i ≤ b) = mass w (fun i => f i < b) := by
  rw [mass_le_partition, h, add_zero]

noncomputable def linearCombination {d q : Nat}
    (w : Fin q → Vec d) (E : Fin q → ℝ) : Vec d :=
  fun k => ∑ i, E i * w i k

def OrthonormalDirections {d q : Nat} (w : Fin q → Vec d) : Prop :=
  ∀ i j, dot (w i) (w j) = if i = j then 1 else 0

theorem dot_comm {d : Nat} (u v : Vec d) : dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_combination_left {d q : Nat}
    (w : Fin q → Vec d) (E : Fin q → ℝ) (v : Vec d) :
    dot (linearCombination w E) v = ∑ i, E i * dot (w i) v := by
  unfold dot linearCombination
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem dot_combination_right {d q : Nat}
    (v : Vec d) (w : Fin q → Vec d) (E : Fin q → ℝ) :
    dot v (linearCombination w E) = ∑ i, E i * dot v (w i) := by
  rw [dot_comm, dot_combination_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_comm (w i) v]

theorem orthonormal_normSq {d q : Nat}
    (w : Fin q → Vec d) (E : Fin q → ℝ)
    (ho : OrthonormalDirections w) :
    normSq (linearCombination w E) = ∑ i, E i^2 := by
  unfold normSq
  rw [dot_combination_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_combination_right]
  have h : (∑ j, E j * dot (w i) (w j)) = E i := by
    classical
    have ht : ∀ j, E j * dot (w i) (w j) =
        if j = i then E i else 0 := by
      intro j
      rw [ho i j]
      by_cases hj : j = i
      · subst j
        simp
      · have hij : i ≠ j := Ne.symm hj
        simp [hj, hij]
    simp only [ht]
    simp
  rw [h]
  ring

-- (12) additionally requires that the chosen max-vector
-- actually lie in the span of the directions; this is an explicit contract.
def HasErrorCoordinates {d q : Nat} (v : Vec d)
    (w : Fin q → Vec d) (E : Fin q → ℝ) : Prop :=
  OrthonormalDirections w ∧ v = linearCombination w E

-- Parsing of a full result with EOS; fuel is an upper bound on the number of steps.
theorem runUntil_sound {T : Type} (p : Predictor T) (stop : T → Bool)
    (fuel : Nat) (s ys : List T)
    (h : runUntil p stop fuel s = some ys) :
    Follows p s ys ∧ ValidEnd stop ys := by
  induction fuel generalizing s ys with
  | zero => simp [runUntil] at h
  | succ n ih =>
    by_cases hs : stop (p s) = true
    · have hy : [p s] = ys := by simpa [runUntil, hs] using h
      subst ys
      exact ⟨by simp [Follows, TraceAll], by simpa [ValidEnd] using hs⟩
    · have hn : stop (p s) = false := by
        cases hv : stop (p s) <;> simp_all
      cases hr : runUntil p stop n (s++[p s]) with
      | none => simp [runUntil, hn, hr] at h
      | some ts =>
        have hy : p s :: ts = ys := by simpa [runUntil, hn, hr] using h
        subst ys
        obtain ⟨hf, hv⟩ := ih (s++[p s]) ts hr
        cases ts with
        | nil => simp [ValidEnd] at hv
        | cons t rest =>
          exact ⟨⟨rfl, hf⟩, ⟨hn, hv⟩⟩

theorem runUntil_correct_iff {T : Type} (ideal eff : Predictor T)
    (stop : T → Bool) (e : List T → ℝ) (τ : ℝ)
    (s ys : List T) (hi : Follows ideal s ys)
    (ha : A2On ideal eff e τ s ys) (hv : ValidEnd stop ys) :
    runUntil eff stop ys.length s = some ys ↔
      traceMax e s ys ≤ τ^2 := by
  constructor
  · intro h
    have hf := (runUntil_sound eff stop ys.length s ys h).1
    exact (traceMax_le_iff e τ s ys).2
      ((follows_iff_within ideal eff e τ s ys hi ha).1 hf)
  · intro h
    apply runUntil_of_follows eff stop s ys hv
    exact (follows_iff_within ideal eff e τ s ys hi ha).2
      ((traceMax_le_iff e τ s ys).1 h)

theorem prefixes_upper {T : Type} (e : List T → ℝ)
    (s ys x : List T) (hx : x ∈ prefixes s ys) :
    e x ≤ traceMax e s ys := by
  induction ys generalizing s with
  | nil => simp [prefixes] at hx
  | cons t ts ih =>
    simp only [prefixes, List.mem_cons] at hx
    rw [traceMax]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih (s++[t]) hx) (le_max_right _ _)

theorem traceMax_attained {T : Type} (e : List T → ℝ)
    (s ys : List T) (hne : ys ≠ []) (hpos : ∀ x, 0 ≤ e x) :
    ∃ x ∈ prefixes s ys, traceMax e s ys = e x := by
  induction ys generalizing s with
  | nil => exact False.elim (hne rfl)
  | cons t ts ih =>
    cases ts with
    | nil =>
      refine ⟨s, by simp [prefixes], ?_⟩
      simp [traceMax, max_eq_left (hpos s)]
    | cons u us =>
      obtain ⟨x, hx, he⟩ := ih (s++[t]) (by simp) 
      change ∃ x ∈ s :: prefixes (s++[t]) (u::us),
        max (e s) (traceMax e (s++[t]) (u::us)) = e x
      by_cases h : traceMax e (s++[t]) (u::us) ≤ e s
      · exact ⟨s, by simp, max_eq_left h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, 
          (max_eq_right (le_of_not_ge h)).trans he⟩

-- M-010/M-011: we connect the abstract trace theorem with the architecture.
theorem model_exact_iff {T : Type} {d : Nat}
    (F : ModelFamily T d) (decode : Vec d → T)
    (ideal eff : F.Param) (τ : ℝ) (s ys : List T)
    (hi : Follows (predict F decode ideal) s ys)
    (ha : A2On (predict F decode ideal) (predict F decode eff)
      (modelErrorSq F ideal eff) τ s ys) :
    generate (predict F decode eff) ys.length s = ys ↔
      traceMax (modelErrorSq F ideal eff) s ys ≤ τ^2 :=
  exact_fixed_length_iff _ _ _ _ _ _ hi ha

theorem model_error_max_attained {T : Type} {d : Nat}
    (F : ModelFamily T d) (ideal eff : F.Param) (s ys : List T)
    (hne : ys ≠ []) :
    ∃ x ∈ prefixes s ys, traceMax (modelErrorSq F ideal eff) s ys =
      modelErrorSq F ideal eff x :=
  traceMax_attained _ _ _ hne (modelErrorSq_nonneg F ideal eff)

theorem coordinates_normSq {d q : Nat} (v : Vec d)
    (w : Fin q → Vec d) (E : Fin q → ℝ)
    (h : HasErrorCoordinates v w E) :
    normSq v = ∑ i, E i^2 := by
  rw [h.2]
  exact orthonormal_normSq w E h.1

theorem max_error_coordinates {T : Type} {d q : Nat}
    (F : ModelFamily T d) (ideal eff : F.Param)
    (s ys x : List T)
    (hm : traceMax (modelErrorSq F ideal eff) s ys =
      modelErrorSq F ideal eff x)
    (w : Fin q → Vec d) (E : Fin q → ℝ)
    (h : HasErrorCoordinates (errorVec F ideal eff x) w E) :
    traceMax (modelErrorSq F ideal eff) s ys = ∑ i, E i^2 := by
  rw [hm]
  exact coordinates_normSq _ w E h

-- Interpretation of true as a hidden step and false as EOS.
-- Both trajectories terminate. An identical architecture does not imply
-- the same presence of an intermediate step. This is a model
-- counterexample, not a measurement of the behavior of a real LLM.
theorem same_family_different_hidden_trace :
    runUntil (predict simpleFamily simpleDecode false) (fun t => !t)
      2 [false] = some [false] ∧
    runUntil (predict simpleFamily simpleDecode true) (fun t => !t)
      2 [false] = some [true,false] := by
  constructor <;>
    norm_num [runUntil, predict, stackOutput, simpleFamily, applyStack, simpleDecode] <;>
    dsimp only [simpleFamily] <;>
    norm_num

-- M-083: invariant of the reference prefix for an arbitrary length.
theorem generate_length {T : Type} (p : Predictor T)
    (n : Nat) (s : List T) : (generate p n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [generate, ih]

theorem generate_split {T : Type} (p : Predictor T)
    (m n : Nat) (s : List T) :
    generate p (m+n) s =
      generate p m s ++ generate p n (s++generate p m s) := by
  induction m generalizing s with
  | zero => simp [generate]
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    simp [generate, ih, List.append_assoc]

theorem ideal_prefix_exact {T : Type} (p : Predictor T)
    (s ys : List T) (h : Follows p s ys) :
    s ++ generate p ys.length s = s ++ ys := by
  rw [(generate_eq_iff p s ys).mpr h]

-- M-011/M-136: the mass of the event of full success is derived from A2
-- without an assumption of independence over tokens or queries.
theorem mass_congr {I : Type} [Fintype I] (w : I → ℝ)
    (P Q : I → Prop) (h : ∀ i, P i ↔ Q i) :
    mass w P = mass w Q := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro i _
  rw [propext (h i)]

structure FiniteInputLaw (I : Type) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = 1

theorem fixed_length_accuracy_mass {I T : Type} [Fintype I]
    (law : FiniteInputLaw I) (ideal eff : Predictor T)
    (e : List T → ℝ) (τ : ℝ) (s ys : I → List T)
    (hi : ∀ i, Follows ideal (s i) (ys i))
    (ha : ∀ i, A2On ideal eff e τ (s i) (ys i)) :
    mass law.w (fun i => generate eff (ys i).length (s i) = ys i) =
      mass law.w (fun i => traceMax e (s i) (ys i) ≤ τ^2) := by
  apply mass_congr
  intro i
  exact exact_fixed_length_iff ideal eff e τ (s i) (ys i) (hi i) (ha i)

theorem fixed_length_accuracy_strict_mass {I T : Type} [Fintype I]
    (law : FiniteInputLaw I) (ideal eff : Predictor T)
    (e : List T → ℝ) (τ : ℝ) (s ys : I → List T)
    (hi : ∀ i, Follows ideal (s i) (ys i))
    (ha : ∀ i, A2On ideal eff e τ (s i) (ys i))
    (hb : mass law.w (fun i => traceMax e (s i) (ys i) = τ^2) = 0) :
    mass law.w (fun i => generate eff (ys i).length (s i) = ys i) =
      mass law.w (fun i => traceMax e (s i) (ys i) < τ^2) := by
  rw [fixed_length_accuracy_mass law ideal eff e τ s ys hi ha]
  exact strict_mass_of_zero_boundary law.w _ _ hb

theorem terminated_accuracy_mass {I T : Type} [Fintype I]
    (law : FiniteInputLaw I) (ideal eff : Predictor T)
    (stop : T → Bool) (e : List T → ℝ) (τ : ℝ)
    (s ys : I → List T) (hi : ∀ i, Follows ideal (s i) (ys i))
    (ha : ∀ i, A2On ideal eff e τ (s i) (ys i))
    (hv : ∀ i, ValidEnd stop (ys i)) :
    mass law.w (fun i => runUntil eff stop (ys i).length (s i) = some (ys i)) =
      mass law.w (fun i => traceMax e (s i) (ys i) ≤ τ^2) := by
  apply mass_congr
  intro i
  exact runUntil_correct_iff ideal eff stop e τ (s i) (ys i) (hi i) (ha i) (hv i)

-- (18): extraction of ANSWER is separated from the whole hidden trajectory.
-- The condition FaithfulExtraction is necessary for transferring iff from the full
-- token trace to the event that the extracted answer matches.
def FaithfulExtraction {T U : Type} (extract : List T → Option (List U))
    (raw : List T) (reference : List U) : Prop :=
  ∀ observed, extract observed = some reference ↔ observed = raw

theorem extracted_accuracy_iff {T U : Type} (ideal eff : Predictor T)
    (extract : List T → Option (List U)) (e : List T → ℝ) (τ : ℝ)
    (s raw : List T) (reference : List U) (hi : Follows ideal s raw)
    (ha : A2On ideal eff e τ s raw)
    (hf : FaithfulExtraction extract raw reference) :
    ParsedMatch reference (extract (generate eff raw.length s)) ↔
      traceMax e s raw ≤ τ^2 := by
  unfold ParsedMatch
  rw [hf]
  exact exact_fixed_length_iff ideal eff e τ s raw hi ha

theorem extraction_counterexample :
    ∃ extract : List Nat → Option (List Nat),
      extract [1,7] = some [7] ∧ extract [2,7] = some [7] ∧
      ([1,7] : List Nat) ≠ [2,7] := by
  refine ⟨fun xs => some (xs.drop 1), rfl, rfl, ?_⟩
  decide

-- From the full trace, the extracted answer can be correct even with
-- a wrong intermediate token. This limits the scope of (11).
theorem faithful_extraction_not_universal :
    ¬ FaithfulExtraction (fun xs : List Nat => some (xs.drop 1)) [1,7] [7] := by
  intro h
  have he := (h [2,7]).mp rfl
  exact (by decide : ([2,7] : List Nat) ≠ [1,7]) he

theorem run_soundness_contract : RunSoundness := by
  intro T p stop fuel s ys h
  exact runUntil_sound p stop fuel s ys h

theorem max_attained_contract : MaxAttained := by
  intro T e s ys hne hp
  exact traceMax_attained e s ys hne hp

end LTIntRelease
