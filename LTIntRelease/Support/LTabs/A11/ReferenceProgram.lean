/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.Composition
import LTIntRelease.Support.LTabs.A11.Transport
import LTIntRelease.Support.Literature.ModernFiniteIdeal

/- Only the exact elementary program and finite-word identities are
   transported. The general existence theorem below uses ClassContract,
   never the pre-existing concrete finite_reference theorem. -/
namespace LTIntRelease.LTabs.A11
noncomputable section
open Classical
open LTIntRelease.Literature.ModernCausal
open FiniteReference
namespace Reference

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A]
  [DecidableEq O] [Nonempty A]

def exceptionProgram {k : ℕ} (D : Finset (List A)) (hD : ValidTable D k)
    (f : List A → O) (g : A → O) : A11.Program (dim A O k) :=
  Transport.fromProgram (refProgram D hD f g)

def outIndex (k : ℕ) (b : O) : Fin (dim A O k) :=
  regIndex A O k (outReg b)

def validBOS (t : ℕ → Option A) (i : ℕ) : Prop :=
  0 < i ∧ ∃ s : ℕ → A, t = bosStream s

def targetBOS (D : Finset (List A)) (f : List A → O) (g : A → O)
    (t : ℕ → Option A) (i : ℕ) : O :=
  referenceTarget D f g
    (fun j => (t (j+1)).getD (Classical.choice (inferInstance : Nonempty A))) i

theorem target_bos (D : Finset (List A)) (f : List A → O) (g : A → O)
    (s : ℕ → A) (i : ℕ) :
    targetBOS D f g (bosStream s) i = referenceTarget D f g s i := by
  unfold targetBOS
  have hs : (fun j => (bosStream s (j+1)).getD
      (Classical.choice (inferInstance : Nonempty A))) = s := by
    funext j; rfl
  rw [hs]

theorem exact_reference_scores {k : ℕ} (D : Finset (List A))
    (hD : ValidTable D k) (f : List A → O) (g : A → O)
    (s : ℕ → A) (i : ℕ) (hi : 0 < i) (b : O) :
    run (exceptionProgram D hD f g)
      (fun t => embedding (O:=O) k (bosStream s t)) 4 i (outIndex (A:=A) k b) =
      (if b = g (s (i-1)) then 1 else 0) +
        (if content s i ∈ D ∧ b = f (content s i) then 2 else 0) := by
  unfold exceptionProgram
  rw [Transport.from_run]
  exact program_exact_output D hD f g s i hi b

theorem exact_reference_margin {k : ℕ} (D : Finset (List A))
    (hD : ValidTable D k) (f : List A → O) (g : A → O)
    (t : ℕ → Option A) (i : ℕ) (hv : validBOS t i)
    (b : O) (hb : b ≠ targetBOS D f g t i) :
    (1:ℝ) ≤ run (exceptionProgram D hD f g)
      (fun j => embedding (O:=O) k (t j)) 4 i
        (outIndex (A:=A) k (targetBOS D f g t i)) -
      run (exceptionProgram D hD f g)
      (fun j => embedding (O:=O) k (t j)) 4 i (outIndex (A:=A) k b) := by
  obtain ⟨hi,s,rfl⟩ := hv
  rw [target_bos] at hb ⊢
  unfold exceptionProgram
  rw [Transport.from_run]
  exact program_reference_margin D hD f g s i hi b hb

theorem finite_exceptions {k : ℕ} (D : Finset (List A)) (hD : ValidTable D k)
    (f : List A → O) (g : A → O)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, Stack P (Option A) O → Prop)
    (hclass : ClassContract (Option A) O belongs) :
    ∃ M : Stack (exceptionProgram D hD f g) (Option A) O,
      belongs M ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ (s : ℕ → A) i, 0 < i →
        ∀ b, b ≠ referenceTarget D f g s i →
          γ ≤ A11.logits M (bosStream s) i (referenceTarget D f g s i) -
            A11.logits M (bosStream s) i b := by
  obtain ⟨M,hmem,γ,hγ,h⟩ := abstract_margin belongs hclass
    (exceptionProgram D hD f g) (embedding (O:=O) k) (outIndex (A:=A) k)
    1 zero_le_one (embedding_bound k)
    validBOS (targetBOS D f g) (exact_reference_margin D hD f g)
  refine ⟨M,hmem,γ,hγ,?_⟩
  intro s i hi b hb
  have hv : validBOS (bosStream s) i := ⟨hi,s,rfl⟩
  have hb' : b ≠ targetBOS D f g (bosStream s) i := by
    rwa [target_bos]
  have hm := h (bosStream s) i hv b hb'
  simpa only [target_bos] using hm

def wordLogits {d : ℕ} {P : A11.Program d} (M : Stack P (Option A) O)
    (p : List A) : O → ℝ :=
  A11.logits M (bosStream (FiniteIdeal.streamOf p)) p.length

def wordTarget (D : Finset (List A)) (f : List A → O) (g : A → O)
    (p : List A) : O :=
  if p ∈ D then f p else g (FiniteIdeal.streamOf p (p.length-1))

theorem word_tail_index (p : List A) (hp : 0 < p.length) :
    FiniteIdeal.streamOf p (p.length-1) = p[p.length-1]'(by omega) :=
  FiniteIdeal.streamOf_get p (p.length-1) (by omega)

theorem finite_exceptions_words (D : Finset (List A))
    (hD : ∀ p ∈ D, 0 < p.length) (f : List A → O) (g : A → O)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, Stack P (Option A) O → Prop)
    (hclass : ClassContract (Option A) O belongs) :
    ∃ M : Stack (exceptionProgram D (FiniteIdeal.table_valid D hD) f g) (Option A) O,
      belongs M ∧ ∃ γ : ℝ, 0 < γ ∧
        ∀ p : List A, 0 < p.length → ∀ b, b ≠ wordTarget D f g p →
          γ ≤ wordLogits M p (wordTarget D f g p) - wordLogits M p b := by
  obtain ⟨M,hm,γ,hγ,h⟩ := finite_exceptions D (FiniteIdeal.table_valid D hD)
    f g belongs hclass
  refine ⟨M,hm,γ,hγ,?_⟩
  intro p hp b hb
  have ht : referenceTarget D f g (FiniteIdeal.streamOf p) p.length =
      wordTarget D f g p := by
    simp only [referenceTarget,FiniteIdeal.content_streamOf,wordTarget]
  have hb' : b ≠ referenceTarget D f g (FiniteIdeal.streamOf p) p.length := by
    rwa [ht]
  have hz := h (FiniteIdeal.streamOf p) p.length hp b hb'
  rwa [ht] at hz

theorem finite_table_strict (D : Finset (List A))
    (hD : ∀ p ∈ D, 0 < p.length) (f : List A → O) (g : A → O)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, Stack P (Option A) O → Prop)
    (hclass : ClassContract (Option A) O belongs) :
    ∃ M : Stack (exceptionProgram D (FiniteIdeal.table_valid D hD) f g) (Option A) O,
      belongs M ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ p ∈ D, ∀ b, b ≠ f p →
        γ ≤ wordLogits M p (f p) - wordLogits M p b := by
  obtain ⟨M,hm,γ,hγ,h⟩ := finite_exceptions_words D hD f g belongs hclass
  refine ⟨M,hm,γ,hγ,?_⟩
  intro p hp b hb
  have ht : wordTarget D f g p=f p := by simp [wordTarget,hp]
  have hb' : b ≠ wordTarget D f g p := by rwa [ht]
  have hz := h p (hD p hp) b hb'
  rwa [ht] at hz

end Reference
end
end LTIntRelease.LTabs.A11
