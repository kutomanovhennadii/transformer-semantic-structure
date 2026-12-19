/- Formation and reuse of semantic structures.
Related numbered paper statements: 320, 335, 336, 339. -/
import LTIntRelease.Chapter06.Core.CentralSignalBridge

import LTIntRelease.Chapter06.Core.LanguageSignal

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section LanguageClosure

variable {Ω A X T O : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype T] [DecidableEq T]
  [Fintype O] [DecidableEq O]

-- A loss at a prefix is the actual conditional expectation of its
-- token losses. The language weights are constant under differentiation.

def languagePrefixLoss (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (tokenLoss : X→A→(O→ℝ)→ℝ) (x : X) (v : O→ℝ) : ℝ :=
  ∑ a,contP μ Y (pref x) [a]*tokenLoss x a v

def languagePrefixDerivative (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (d : X→A→(O→ℝ)→L[ℝ] ℝ) (x : X) :
    (O→ℝ)→L[ℝ] ℝ :=
  ∑ a,contP μ Y (pref x) [a] • d x a

def ladderSignal (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (unit : Ω→T) (d : X→A→(O→ℝ)→L[ℝ] ℝ) (t : T) (x : X) (o : O) : ℝ :=
  typeMass μ Y unit (pref x) t *
    ∑ a,condLaw μ Y unit (pref x) t (cyl Y (pref x++[a]))*d x a (coordBasis o)

/- Paper statement 320 (partial). -/
theorem languagePrefixLoss_hasFDerivAt
    (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (tokenLoss : X→A→(O→ℝ)→ℝ) (d : X→A→(O→ℝ)→L[ℝ] ℝ)
    (x : X) (v : O→ℝ)
    (hd : ∀ a,HasFDerivAt (tokenLoss x a) (d x a) v) :
    HasFDerivAt (languagePrefixLoss μ Y pref tokenLoss x)
      (languagePrefixDerivative μ Y pref d x) v :=
  LTIntRelease.LTInt.P04.weighted_risk_derivative v
    (fun a=>contP μ Y (pref x) [a]) (tokenLoss x) (d x) hd

/- Paper statement 320 (partial). -/
theorem actual_language_signal_partition
    (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (unit : Ω→T) (hμ : ∀ ω,0≤μ ω)
    (hm : ∀ x,0<cylP μ Y (pref x))
    (d : X→A→(O→ℝ)→L[ℝ] ℝ) (x : X) (o : O) :
    cylP μ Y (pref x)*languagePrefixDerivative μ Y pref d x (coordBasis o)=
      ∑ t,ladderSignal μ Y pref unit d t x o := by
  let grad : A→O→ℝ := fun a o=>d x a (coordBasis o)
  have hp := congrFun (prefix_weighted_score μ Y (pref x) grad (hm x)) o
  have ht := congrFun (language_ladder_score μ Y unit hμ (pref x) grad) o
  unfold languagePrefixDerivative ladderSignal
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact hp.trans ht

-- S1: every upper ladder level can be used independently. Actual
-- derivatives of token losses enter the same causal prefix risk.

/- Paper statement 339 (partial). -/
theorem actual_class_ladder_force {Z S I : Type*}
    [Fintype Z] [Fintype S] [DecidableEq S] [DecidableEq X]
    [Fintype I] [DecidableEq I]
    (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (unit : Ω→T) (hμ : ∀ ω,0≤μ ω)
    (hm : ∀ x,0<cylP μ Y (pref x))
    (tag : Z→S) (inc : Z→X)
    (ancestor : X→X→Prop) [DecidableRel ancestor]
    (U : Set (X→I→ℝ)) (ho : IsOpen U)
    (tokenLoss : X→A→(O→ℝ)→ℝ)
    (suffix : X→(X→I→ℝ)→(O→ℝ))
    (hc : CausalOn ancestor U suffix) (z : X→I→ℝ) (hz : z∈U)
    (ds : X→(X→I→ℝ)→L[ℝ] (O→ℝ))
    (d : X→A→(O→ℝ)→L[ℝ] ℝ)
    (hs : ∀ x,HasFDerivAt (suffix x) (ds x) z)
    (hd : ∀ x a,HasFDerivAt (tokenLoss x a) (d x a) (suffix x z))
    (s : S) (i : I) :
    let R := prefixRisk (fun x=>cylP μ Y (pref x))
      (languagePrefixLoss μ Y pref tokenLoss) suffix
    classSum tag (fun k=>boundarySensitivity (fderiv ℝ R z) (inc k) i) s =
      ∑ t,∑ k∈univ.filter (fun k=>tag k=s),
        ∑ x∈univ.filter (fun x=>ancestor (inc k) x),
          ∑ o,ds x (tableBasis (inc k,i)) o*ladderSignal μ Y pref unit d t x o := by
  dsimp
  let p := fun x=>cylP μ Y (pref x)
  let loss := languagePrefixLoss μ Y pref tokenLoss
  let dl := languagePrefixDerivative μ Y pref d
  have hl : ∀ x,HasFDerivAt (loss x) (dl x) (suffix x z) :=
    fun x=>languagePrefixLoss_hasFDerivAt μ Y pref tokenLoss d x _ (hd x)
  apply classReader_ladder_force tag inc ancestor
    (boundarySensitivity (fderiv ℝ (prefixRisk p loss suffix) z))
    (fun k x i o=>ds x (tableBasis (k,i)) o)
    (fun x o=>p x*dl x (coordBasis o))
    (ladderSignal μ Y pref unit d) _ _ s i
  · intro k i
    rw [actual_prefix_sensitivity ancestor U ho p loss suffix hc z hz ds dl hs hl]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro o ho'
    ring
  · exact actual_language_signal_partition μ Y pref unit hμ hm d

end LanguageClosure

section InactiveClosure

variable {X A I O J V W : Type*}
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] [NormedAddCommGroup W] [NormedSpace ℝ W]

-- R3 and deficit imply nonzero boundary sensitivity of the actual risk,
-- rather than taking that sensitivity as a new independent hypothesis.

/- Paper statements 336 (partial), 339 (partial). -/
theorem actual_working_inactive_excluded
    (pref : X→List A) (hinj : Function.Injective pref)
    [DecidableRel (PrefixAnc pref)]
    (U : Set (X→I→ℝ)) (ho : IsOpen U) (p : X→ℝ)
    (loss : X→(O→ℝ)→ℝ) (suffix : X→(X→I→ℝ)→(O→ℝ))
    (hc : CausalOn (PrefixAnc pref) U suffix) (b : X→I→ℝ) (hb : b∈U)
    (ds : X→(X→I→ℝ)→L[ℝ] (O→ℝ)) (dl : X→(O→ℝ)→L[ℝ] ℝ)
    (hs : ∀ x,HasFDerivAt (suffix x) (ds x) b)
    (hl : ∀ x,HasFDerivAt (loss x) (dl x) (suffix x b))
    (hdiag : ∀ x,(∃ o,p x*dl x (coordBasis o)≠0)→
      ∃ i,∑ o,ds x (tableBasis (x,i)) o*(p x*dl x (coordBasis o))≠0)
    (hdef : ∃ x o,p x*dl x (coordBasis o)≠0)
    (u : X→V) (hu : Function.Injective u)
    (feature : W→V→J→ℝ) (D : Set W) (w0 : W)
    (hw0 : w0∈D) (hopen : IsOpen D) (hconn : IsPreconnected D)
    (hana : ∀ v j,AnalyticOnNhd ℝ (fun w=>feature w v j) D)
    (hspan : Submodule.span ℝ
      (Set.range (fun wj : D×J=>fun v=>feature wj.1.val v wj.2))=⊤) :
    ¬ IsLocalMin (fun z : (I→J→ℝ)×W=>
      prefixRisk p loss suffix (slotTable b z.1 (fun x=>feature z.2 (u x)))) (0,w0) := by
  let R := prefixRisk p loss suffix
  let L := fderiv ℝ R b
  have hR0 := prefixRisk_derivative p loss suffix b ds dl hs hl
  have hR : HasFDerivAt R L b := by
    dsimp [R,L]
    rw [hR0.fderiv]
    exact hR0
  have he := actual_prefix_R3 pref hinj U ho p loss suffix hc b hb ds dl hs hl hdiag
  have hn : ∃ x i,boundarySensitivity L x i≠0 := by
    by_contra h
    push_neg at h
    obtain ⟨x,o,hxo⟩ := hdef
    exact hxo (he.mp h x o)
  exact working_inactive_excluded R b L hR u hu feature D w0 hw0 hopen hconn hana hspan hn

-- Lift the inactive-slot exclusion back to the full independent parameter
-- space, requiring the actual local restriction, not a global minimum.

/- Paper statement 335 (partial). -/
theorem full_local_min_excluded_by_slot {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q]
    (R : P→ℝ) (embed : Q→P) (q : Q)
    (hc : ContinuousAt embed q)
    (hn : ¬ IsLocalMin (R ∘ embed) q) :
    ¬ IsLocalMin R (embed q) :=
  fun h=>hn (h.comp_continuous hc)

end InactiveClosure

end

end LTIntRelease.LTInt.P05

