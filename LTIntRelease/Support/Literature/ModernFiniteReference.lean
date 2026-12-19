/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernProgramSimulation

namespace LTIntRelease.Literature.ModernCausal.FiniteReference
open scoped BigOperators
open Classical LocalMaps DenseHeads DenseDecoder BOSCode AnchorSimulation ReferenceBlocks ProgramSimulation
noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O] [Nonempty A]

-- A finite set of ordinary residual registers, no external table lookup
-- at inference time. The exception table is compiled into finite weights.
abbrev Tag (A : Type) (k : ℕ) := Fin k×A
abbrev Reg (A O : Type) (k : ℕ) := Option A ⊕ (Unit ⊕ (Tag A k ⊕ (Tag A k ⊕ O)))
def dim (A O : Type) [Fintype A] [Fintype O] (k : ℕ) : ℕ := Fintype.card (Reg A O k)
def regIndex (A O : Type) [Fintype A] [Fintype O] (k : ℕ) :
    Reg A O k ≃ Fin (dim A O k) := Fintype.equivFin _
def tokReg {k : ℕ} (a : Option A) : Reg A O k := Sum.inl a
def qReg {k : ℕ} : Reg A O k := Sum.inr (Sum.inl ())
def tagReg {k : ℕ} (t : Tag A k) : Reg A O k := Sum.inr (Sum.inr (Sum.inl t))
def avgReg {k : ℕ} (t : Tag A k) : Reg A O k := Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
def outReg {k : ℕ} (b : O) : Reg A O k := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def readReg {k : ℕ} (x : V (dim A O k)) (r : Reg A O k) : ℝ :=
  x (regIndex A O k r)
def fromReg {k : ℕ} (x : Reg A O k→ℝ) : V (dim A O k) :=
  fun j=>x ((regIndex A O k).symm j)
theorem read_from {k : ℕ} (x : Reg A O k→ℝ) (r : Reg A O k) :
    readReg (fromReg x) r=x r := by simp [readReg,fromReg]

def pick {k : ℕ} (r : Reg A O k) (j : Fin (dim A O k)) : ℝ :=
  if j=regIndex A O k r then 1 else 0
theorem pick_sum {k : ℕ} (r : Reg A O k) (x : V (dim A O k)) :
    (∑ j,pick r j*x j)=readReg x r := by
  simp [pick,readReg,ite_mul,Finset.sum_ite_eq']

def embedding (k : ℕ) (a : Option A) : V (dim A O k) :=
  fromReg (fun r=>if r=tokReg a then 1 else 0)
theorem embedding_bound (k : ℕ) (a : Option A) :
    Cube 1 (embedding (O:=O) k a) := by
  intro j
  unfold embedding fromReg
  dsimp only
  split <;> norm_num

-- Copy a specified source register into a fresh destination via uniform
-- causal attention. Each output row either selects one source or is zero.
def routeMean {k : ℕ} (route : Reg A O k→Option (Reg A O k)) : MeanSpec (dim A O k) :=
  ⟨fun i j=>match route ((regIndex A O k).symm i) with
    | none=>0
    | some r=>pick r j,fun _=>0⟩

theorem routeMean_read {k : ℕ} (route : Reg A O k→Option (Reg A O k))
    (u : State (dim A O k)) (i : ℕ) (r : Reg A O k) :
    readReg (idealMean (routeMean route) u i) r=
      match route r with
      | none=>0
      | some t=>Hardy.mean i (fun j=>readReg (u j) t) := by
  unfold readReg idealMean routeMean affineValue
  simp only [Equiv.symm_apply_apply,zero_add]
  cases h:route r with
  | none=>simp [Hardy.mean]
  | some t=>
    congr 1
    funext j
    exact pick_sum t (u j)

def qRoute {k : ℕ} : Reg A O k→Option (Reg A O k)
  | .inr (.inl _)=>some (tokReg none)
  | _=>none
def avgRoute {k : ℕ} : Reg A O k→Option (Reg A O k)
  | .inr (.inr (.inr (.inl t)))=>some (tagReg t)
  | _=>none

-- Finite ReLU projection in explicit matrix form. Hidden index H may
-- be a product or a finite set of lists; it is compiled to Fin(width).
def ffFrom {k : ℕ} {H : Type} [Fintype H]
    (w : H→Fin (dim A O k)→ℝ) (b : H→ℝ) (o : Reg A O k→H→ℝ) :
    FFSpec (dim A O k) where
  width := Fintype.card H
  W := fun h=>w ((Fintype.equivFin H).symm h)
  bias := fun h=>b ((Fintype.equivFin H).symm h)
  out := fun j h=>o ((regIndex A O k).symm j) ((Fintype.equivFin H).symm h)

theorem ffFrom_read {k : ℕ} {H : Type} [Fintype H]
    (w : H→Fin (dim A O k)→ℝ) (b : H→ℝ) (o : Reg A O k→H→ℝ)
    (u : V (dim A O k)) (r : Reg A O k) :
    readReg (idealFF (ffFrom w b o) u) r=
      ∑ h,o r h*relu (affineValue (w h) (b h) u) := by
  unfold readReg idealFF ffFrom
  simp only [Equiv.symm_apply_apply]
  exact (Fintype.equivFin H).symm.sum_comp (fun h=>o r h*relu (affineValue (w h) (b h) u))

def tagPos {k : ℕ} (t : Tag A k) : ℕ := t.1.val+1
def hingeShift (j : ℕ) (h : Fin 3) : ℝ := if h=0 then sep j else if h=1 then 0 else -sep j
def hingeCoeff (h : Fin 3) : ℝ := if h=1 then -2 else 1

def tagWeights (k : ℕ) (h : Tag A k×Fin 3) (j : Fin (dim A O k)) : ℝ :=
  pick (qReg : Reg A O k) j+2*pick (tokReg (some h.1.2)) j
def tagBias {k : ℕ} (h : Tag A k×Fin 3) : ℝ :=
  -(q (tagPos h.1)+2)+hingeShift (tagPos h.1) h.2
def tagOutput {k : ℕ} (r : Reg A O k) (h : Tag A k×Fin 3) : ℝ :=
  if r=tagReg h.1 then hingeCoeff h.2/sep (tagPos h.1) else 0
def tagFF (k : ℕ) : FFSpec (dim A O k) :=
  ffFrom (tagWeights (A:=A) (O:=O) k) tagBias tagOutput

theorem tag_affine {k : ℕ} (h : Tag A k×Fin 3) (u : V (dim A O k)) :
    affineValue (tagWeights (O:=O) k h) (tagBias h) u=
      readReg u qReg+2*readReg u (tokReg (some h.1.2))-(q (tagPos h.1)+2)+
        hingeShift (tagPos h.1) h.2 := by
  unfold affineValue tagWeights tagBias
  simp_rw [add_mul,mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,pick_sum,pick_sum]
  ring

theorem tagFF_read {k : ℕ} (u : V (dim A O k)) (r : Reg A O k) :
    readReg (idealFF (tagFF k) u) r=
      match r with
      | .inr (.inr (.inl t))=>tentHinges (q (tagPos t)+2) (sep (tagPos t))
          (readReg u qReg+2*readReg u (tokReg (some t.2)))
      | _=>0 := by
  unfold tagFF
  rw [ffFrom_read]
  simp_rw [tag_affine]
  rcases r with r|r
  · simp [tagOutput,tagReg]
  rcases r with r|r
  · simp [tagOutput,tagReg]
  rcases r with t|r
  · rw [Fintype.sum_prod_type]
    simp only [tagOutput,tagReg,Sum.inr.injEq,Sum.inl.injEq]
    have he : (∑ t' : Tag A k,∑ h : Fin 3,
        (if t=t' then hingeCoeff h/sep (tagPos t') else 0)*
          relu (readReg u qReg+2*readReg u (tokReg (some t'.2))-
            (q (tagPos t')+2)+hingeShift (tagPos t') h))=
        ∑ h : Fin 3,hingeCoeff h/sep (tagPos t)*
          relu (readReg u qReg+2*readReg u (tokReg (some t.2))-
            (q (tagPos t)+2)+hingeShift (tagPos t) h) := by
      simp_rw [ite_mul,zero_mul,Finset.sum_ite_irrel]
      simp [Finset.sum_ite_eq]
    rw [he]
    unfold tentHinges
    simp [Fin.sum_univ_succ,hingeShift,hingeCoeff]
    ring
  · simp [tagOutput,tagReg]

-- D is the finite exception set, never an inference-time input.
-- All its members have 1..k content tokens.
def ValidTable (D : Finset (List A)) (k : ℕ) : Prop :=
  ∀ p∈D,0<p.length ∧ p.length≤k

def wordTag {k : ℕ} (p : List A) (h:p.length≤k) (j : Fin p.length) : Tag A k :=
  (⟨j.val,j.isLt.trans_le h⟩,p.get j)

def decodeWeights {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (h : A ⊕ ↥D) (j : Fin (dim A O k)) : ℝ :=
  match h with
  | .inl a=>pick (tokReg (some a)) j
  | .inr p=>∑ t : Fin p.val.length,pick (avgReg (wordTag p.val (hD p.val p.property).2 t)) j
def decodeBias (D : Finset (List A)) (h : A ⊕ ↥D) : ℝ :=
  match h with
  | .inl _=>0
  | .inr p=> -(ownScore p.val.length-sep p.val.length)
def decodeOut {k : ℕ} (D : Finset (List A)) (f : List A→O) (g : A→O)
    (r : Reg A O k) (h : A ⊕ ↥D) : ℝ :=
  match h with
  | .inl a=>if r=outReg (g a) then 1 else 0
  | .inr p=>if r=outReg (f p.val) then 2/sep p.val.length else 0
def decodeFF {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (f : List A→O) (g : A→O) : FFSpec (dim A O k) :=
  ffFrom (decodeWeights D hD) (decodeBias D) (decodeOut D f g)

theorem decode_affine_default {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (a : A) (u : V (dim A O k)) :
    affineValue (decodeWeights D hD (.inl a)) (decodeBias D (.inl a)) u=
      readReg u (tokReg (some a)) := by
  unfold affineValue decodeWeights decodeBias
  rw [zero_add,pick_sum]
theorem decode_affine_short {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (p : ↥D) (u : V (dim A O k)) :
    affineValue (decodeWeights D hD (.inr p)) (decodeBias D (.inr p)) u=
      (∑ t : Fin p.val.length,readReg u (avgReg (wordTag p.val (hD p.val p.property).2 t)))-
        (ownScore p.val.length-sep p.val.length) := by
  unfold affineValue decodeWeights decodeBias
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [pick_sum]
  ring

def refProgram {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (f : List A→O) (g : A→O) : Program (dim A O k) :=
  ⟨4,Fin.cases (.mean (routeMean qRoute))
    (Fin.cases (.ff (tagFF k)) (Fin.cases (.mean (routeMean avgRoute))
      (fun _=>.ff (decodeFF D hD f g))))⟩

def u0 (k : ℕ) (s : ℕ→A) : State (dim A O k) := fun i=>embedding k (bosStream s i)
def u1 (k : ℕ) (s : ℕ→A) : State (dim A O k) := idealStep (.mean (routeMean qRoute)) (u0 k s)
def u2 (k : ℕ) (s : ℕ→A) : State (dim A O k) := idealStep (.ff (tagFF k)) (u1 k s)
def u3 (k : ℕ) (s : ℕ→A) : State (dim A O k) := idealStep (.mean (routeMean avgRoute)) (u2 k s)

theorem u0_read {k : ℕ} (s : ℕ→A) (i : ℕ) (r : Reg A O k) :
    readReg (u0 k s i) r=if r=tokReg (bosStream s i) then 1 else 0 := by
  unfold u0 embedding
  rw [read_from]
theorem u1_read {k : ℕ} (s : ℕ→A) (i : ℕ) (r : Reg A O k) :
    readReg (u1 k s i) r=
      match r with
      | .inl a=>if bosStream s i=a then 1 else 0
      | .inr (.inl _)=>q i
      | _=>0 := by
  unfold u1
  change readReg (u0 k s i) r+readReg (idealMean (routeMean qRoute) (u0 k s) i) r=_
  rw [u0_read,routeMean_read]
  rcases r with a|r
  · simp [qRoute,tokReg,eq_comm]
  rcases r with a|r
  · cases a
    simp only [qRoute,tokReg,Sum.inr_ne_inl,if_false,zero_add]
    have h : (fun j=>readReg (u0 (O:=O) k s j) (Sum.inl (none : Option A) : Reg A O k))=
        fun j=>if bosStream s j=none then (1:ℝ) else 0 := by
      funext j
      simp [u0_read,tokReg,eq_comm]
    rw [h]
    convert bos_indicator_mean s i
  · simp [qRoute,tokReg]

theorem u2_read {k : ℕ} (s : ℕ→A) (i : ℕ) (r : Reg A O k) :
    readReg (u2 k s i) r=
      match r with
      | .inl a=>if bosStream s i=a then 1 else 0
      | .inr (.inl _)=>q i
      | .inr (.inr (.inl t))=>tagHinge t.2 (tagPos t) i (bosStream s)
      | _=>0 := by
  unfold u2
  change readReg (u1 k s i) r+readReg (idealFF (tagFF k) (u1 k s i)) r=_
  rw [u1_read,tagFF_read]
  rcases r with a|r
  · simp
  rcases r with a|r
  · simp
  rcases r with t|r
  · simp only [zero_add]
    rw [u1_read,u1_read]
    rfl
  · simp

theorem u3_read {k : ℕ} (s : ℕ→A) (i : ℕ) (r : Reg A O k) :
    readReg (u3 k s i) r=
      match r with
      | .inl a=>if bosStream s i=a then 1 else 0
      | .inr (.inl _)=>q i
      | .inr (.inr (.inl t))=>tagHinge t.2 (tagPos t) i (bosStream s)
      | .inr (.inr (.inr (.inl t)))=>tagMean t.2 (tagPos t) i (bosStream s)
      | .inr (.inr (.inr (.inr _)))=>0 := by
  unfold u3
  change readReg (u2 k s i) r+readReg (idealMean (routeMean avgRoute) (u2 k s) i) r=_
  rw [u2_read,routeMean_read]
  rcases r with a|r
  · simp [avgRoute]
  rcases r with a|r
  · simp [avgRoute]
  rcases r with t|r
  · simp [avgRoute]
  rcases r with t|b
  · simp only [avgRoute,zero_add]
    unfold tagMean
    congr 1
    funext j
    rw [u2_read]
    rfl
  · simp [avgRoute]

def content (s : ℕ→A) (i : ℕ) : List A := List.ofFn (fun j : Fin i=>s j.val)
theorem content_length (s : ℕ→A) (i : ℕ) : (content s i).length=i := by simp [content]
theorem content_get (s : ℕ→A) (i : ℕ) (j : Fin (content s i).length) :
    (content s i).get j=s j.val := by
  simp [content,List.get_eq_getElem,List.getElem_ofFn]

theorem bump_content (p : List A) (hp:0<p.length) (s : ℕ→A) (i : ℕ) :
    shortBump p.length (fun j=>p.get j) (bosStream s) i=
      if p=content s i then 1 else 0 := by
  by_cases h:p=content s i
  · rw [if_pos h]
    subst p
    have he : (content s i).length=i := content_length s i
    have hm := shortBump_match (content s i).length (fun j=>(content s i).get j) (bosStream s)
      (by intro j; simp [bosStream,content,List.get_eq_getElem,List.getElem_ofFn])
    exact (congrArg (shortBump (content s i).length (fun j=>(content s i).get j) (bosStream s))
      he.symm).trans hm
  · rw [if_neg h]
    apply shortBump_other _ hp
    by_cases hi:i=p.length
    · right
      refine _root_.not_forall_not.mp ?_
      intro hn
      apply h
      apply List.ext_getElem
      · rw [content_length,hi]
      · intro j hj hj'
        have he := not_not.mp (hn ⟨j,hj⟩)
        simp [bosStream,List.get_eq_getElem] at he
        simpa [content,List.getElem_ofFn] using he.symm
    · exact Or.inl hi

theorem decode_output {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (f : List A→O) (g : A→O) (s : ℕ→A) (i : ℕ) (hi:0< i) (b : O) :
    readReg (idealFF (decodeFF D hD f g) (u3 k s i)) (outReg b)=
      (if b=g (s (i-1)) then 1 else 0)+
        (if content s i∈D ∧ b=f (content s i) then 2 else 0) := by
  unfold decodeFF
  rw [ffFrom_read,Fintype.sum_sum_type]
  have hdefault : (∑ a : A,decodeOut (k:=k) D f g (outReg b) (.inl a)*
      relu (affineValue (decodeWeights (O:=O) D hD (.inl a)) (decodeBias D (.inl a))
        (u3 (O:=O) k s i)))=
      (if b=g (s (i-1)) then 1 else 0) := by
    simp_rw [decode_affine_default,u3_read]
    have hb : bosStream s i=some (s (i-1)) := by cases i <;> simp_all [bosStream]
    rw [hb]
    simp only [tokReg,Sum.inl.injEq,Option.some.injEq]
    have he : ∀ a : A,relu (if s (i-1)=a then 1 else 0)=(if a=s (i-1) then 1 else 0) := by
      intro a
      by_cases hh:a=s (i-1) <;> simp [relu,hh,eq_comm]
    simp_rw [he]
    simp [decodeOut,outReg,ite_mul,mul_ite,Finset.sum_ite_eq',eq_comm]
  have hshort : ∀ p : ↥D,affineValue (decodeWeights (O:=O) D hD (.inr p))
      (decodeBias D (.inr p)) (u3 (O:=O) k s i)=
      shortScore p.val.length (fun j=>p.val.get j) (bosStream s) i-
        (ownScore p.val.length-sep p.val.length) := by
    intro p
    rw [decode_affine_short]
    unfold shortScore
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [u3_read]
    rfl
  rw [hdefault]
  congr 1
  simp_rw [hshort]
  have hterm : ∀ p : ↥D,decodeOut (k:=k) D f g (outReg b) (.inr p)*
      relu (shortScore p.val.length (fun j=>p.val.get j) (bosStream s) i-
        (ownScore p.val.length-sep p.val.length))=
      if p.val=content s i ∧ b=f p.val then 2 else 0 := by
    intro p
    have hb := bump_content p.val (hD p.val p.property).1 s i
    by_cases h:b=f p.val
    · simp only [decodeOut,outReg,Sum.inr.injEq,if_pos h]
      have he : (2/sep p.val.length)*relu (shortScore p.val.length (fun j=>p.val.get j) (bosStream s) i-
          (ownScore p.val.length-sep p.val.length))=
          2*shortBump p.val.length (fun j=>p.val.get j) (bosStream s) i := by
        unfold shortBump
        ring
      rw [he,hb]
      by_cases hh:p.val=content s i <;> simp [hh,h]
    · simp [decodeOut,outReg,h]
  simp_rw [hterm]
  by_cases hmem:content s i∈D
  · let p0 : ↥D:=⟨content s i,hmem⟩
    by_cases hb:b=f (content s i)
    · have he : ∀ p : ↥D,(if p.val=content s i ∧ b=f p.val then (2:ℝ) else 0)=
        if p=p0 then 2 else 0 := by
        intro p
        by_cases hp:p=p0
        · subst p; simp [p0,hb]
        · have hv:p.val≠content s i := fun h=>hp (Subtype.ext h)
          simp [hp,hv]
      simp_rw [he]
      simp [hmem,hb,Finset.sum_ite_eq']
    · have he : ∀ p : ↥D,¬(p.val=content s i ∧ b=f p.val) := by
        intro p hh
        exact hb (by have h2 := hh.2; rwa [hh.1] at h2)
      simp [he,hmem,hb]
  · have he : ∀ p : ↥D,¬(p.val=content s i ∧ b=f p.val) := by
      intro p hh
      exact hmem (by simpa [hh.1] using p.property)
    simp [he,hmem]

def referenceTarget (D : Finset (List A)) (f : List A→O) (g : A→O) (s : ℕ→A) (i : ℕ) : O :=
  if content s i∈D then f (content s i) else g (s (i-1))

theorem program_exact_output {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (f : List A→O) (g : A→O) (s : ℕ→A) (i : ℕ) (hi:0< i) (b : O) :
    readReg (idealStates (refProgram D hD f g) (u0 k s) 4 i) (outReg b)=
      (if b=g (s (i-1)) then 1 else 0)+
        (if content s i∈D ∧ b=f (content s i) then 2 else 0) := by
  have he : idealStates (refProgram D hD f g) (u0 k s) 4=
      idealStep (.ff (decodeFF D hD f g)) (u3 k s) := by
    rfl
  rw [he]
  change readReg (u3 k s i) (outReg b)+
    readReg (idealFF (decodeFF D hD f g) (u3 k s i)) (outReg b)=_
  rw [u3_read]
  change 0+_ =_
  rw [zero_add]
  exact decode_output D hD f g s i hi b

theorem program_reference_margin {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (f : List A→O) (g : A→O) (s : ℕ→A) (i : ℕ) (hi:0< i) :
    Margin (fun b=>readReg (idealStates (refProgram D hD f g) (u0 k s) 4 i)
      (outReg b)) (referenceTarget D f g s i) 1 := by
  intro b hb
  dsimp only
  rw [program_exact_output D hD f g s i hi,program_exact_output D hD f g s i hi]
  unfold referenceTarget at hb ⊢
  by_cases h:content s i∈D
  · simp only [h,true_and,if_true] at hb ⊢
    rw [if_neg hb]
    split <;> split <;> norm_num
  · simp [h] at hb ⊢
    simp [hb]

-- The finite reference is an ACTUAL compiled four-block RoPE model,
-- with pre-RMSNorm, SwiGLU, fixed parameters and final norm.
-- Only its weights depend on the finite table and target law.
theorem finite_reference {k : ℕ} (D : Finset (List A)) (hD:ValidTable D k)
    (f : List A→O) (g : A→O) (ε : ℝ) (he:0<ε) :
    ∃ m : ℕ,∃ δ : ℝ,0<δ ∧∀ s : ℕ→A,∀ i,0< i→
      Margin (logits (compileModel (refProgram D hD f g) (embedding (O:=O) k)
        (fun b=>regIndex A O k (outReg b)) ε he m) (bosStream s) i)
        (referenceTarget D f g s i) δ := by
  let valid : (ℕ→Option A)→ℕ→Prop := fun t i=>0< i ∧ ∃ s : ℕ→A,t=bosStream s
  let target : (ℕ→Option A)→ℕ→O := fun t i=>
    referenceTarget D f g (fun j=> (t (j+1)).getD (Classical.choice (inferInstance : Nonempty A))) i
  have htarget : ∀ s : ℕ→A,∀ i,target (bosStream s) i=referenceTarget D f g s i := by
    intro s i
    have hs : (fun j=>(bosStream s (j+1)).getD (Classical.choice (inferInstance : Nonempty A)))=s := by
      funext j; rfl
    unfold target
    rw [hs]
  have hprogram : ∀ t i,valid t i→∀ b,b≠target t i→(1:ℝ)≤
      idealStates (refProgram D hD f g) (fun j=>embedding (O:=O) k (t j)) 4 i
          (regIndex A O k (outReg (target t i)))-
        idealStates (refProgram D hD f g) (fun j=>embedding (O:=O) k (t j)) 4 i
          (regIndex A O k (outReg b)) := by
    intro t i ht b hb
    obtain ⟨hi,s,rfl⟩ := ht
    rw [htarget] at hb ⊢
    exact program_reference_margin D hD f g s i hi b hb
  obtain ⟨m,δ,hδ,hm⟩ := compile_margin (refProgram D hD f g)
    (embedding (O:=O) k) (fun b=>regIndex A O k (outReg b)) ε 1 1
    he zero_le_one zero_lt_one (embedding_bound k) valid target hprogram
  refine ⟨m,δ,hδ,?_⟩
  intro s i hi
  have hh := hm (bosStream s) i ⟨hi,s,rfl⟩
  rwa [htarget] at hh

end
end LTIntRelease.Literature.ModernCausal.FiniteReference
