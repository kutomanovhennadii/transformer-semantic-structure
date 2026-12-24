/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 95, Theorem 96. -/
import LTIntRelease.Support.LTabs.A11.Primitive
import LTIntRelease.Support.LTabs.A01.Spaces
import LTIntRelease.Support.LTabs.A07.Geometry

/- The stack is an interface to a declared transformer profile, not
   a definition of the entire class of transformers. Membership and
   concrete architecture are discharged by separate bridges. -/
namespace LTIntRelease.LTabs.A11
noncomputable section

/- Paper: Definition 95 "Component conditions" (Section 1.6). -/
structure Stack {d : ℕ} (P : Program d) (A O : Type*) where
  physicalWidth : ℕ
  encode : Work d → Work physicalWidth
  decode : Work physicalWidth → Work d
  leftInverse : Function.LeftInverse decode encode
  embed : A → Work physicalWidth
  block : Fin P.depth → Stream physicalWidth → Stream physicalWidth
  block_prefix : ∀ l, prefixMap (block l)
  readout : Work physicalWidth → O → ℝ

def mapStream {d h : ℕ} (f : Work d → Work h) (u : Stream d) : Stream h :=
  fun i => f (u i)

def physicalRun {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (s : ℕ → A) : ℕ → Stream M.physicalWidth
  | 0 => fun i => M.embed (s i)
  | l+1 => if h : l < P.depth then M.block ⟨l,h⟩ (physicalRun M s l)
      else physicalRun M s l

def decodedRun {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (s : ℕ → A) (l : ℕ) : Stream d :=
  mapStream M.decode (physicalRun M s l)

def logits {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (s : ℕ → A) (i : ℕ) : O → ℝ :=
  M.readout (physicalRun M s P.depth i)

/- Paper: Definition 95 "Component conditions" (Section 1.6). -/
def LocalContract {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (emb : A → Work d) (R δ : ℝ) : Prop :=
  (∀ a, M.embed a = M.encode (emb a)) ∧
  ∀ (l : Fin P.depth) (u : Stream d), Cube R u →
    ∃ v : Stream d,
      M.block l (mapStream M.encode u) = mapStream M.encode v ∧
      Close v (step (P.op l) u) δ

/- Paper: Definition 95 "Component conditions" (Section 1.6). -/
def ScoreContract {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (r : O → Fin d) (R lam e : ℝ) : Prop :=
  ∀ u : Work d, (∀ j, |u j| ≤ R) →
    ∃ c a : ℝ, lam ≤ a ∧
      ∀ b, |M.readout (M.encode u) b - (a * u (r b) + c)| ≤ e

-- A class predicate is independent of the target function. The contract
-- quantifies only over finite sequences of elementary means and hinges.
/- Paper: Definition 95 "Component conditions" (Section 1.6);
   Theorem 96 "Finite interpolation" (Section 1.6). -/
def ClassContract (A O : Type*) 
    (belongs : ∀ {d : ℕ} {P : Program d}, Stack P A O → Prop) : Prop :=
  ∀ (d : ℕ) (P : Program d) (emb : A → Work d) (r : O → Fin d)
    (R δ : ℝ), 0 ≤ R → 0 < δ →
    ∃ (M : Stack P A O) (lam e : ℝ),
      belongs M ∧ 0 < lam ∧ 0 ≤ e ∧ e < lam/4 ∧
      LocalContract M emb R δ ∧ ScoreContract M r R lam e

def HasMargin {A O : Type*} (z : (ℕ → A) → ℕ → O → ℝ)
    (valid : (ℕ → A) → ℕ → Prop) (target : (ℕ → A) → ℕ → O) (γ : ℝ) : Prop :=
  ∀ s i, valid s i → ∀ b, b ≠ target s i →
    γ ≤ z s i (target s i) - z s i b

def UniformRealizes {A O : Type*} (z : (ℕ → A) → ℕ → O → ℝ)
    (valid : (ℕ → A) → ℕ → Prop) (target : (ℕ → A) → ℕ → O) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ HasMargin z valid target γ

def StrictRealizes {A O : Type*} (z : (ℕ → A) → ℕ → O → ℝ)
    (valid : (ℕ → A) → ℕ → Prop) (target : (ℕ → A) → ℕ → O) : Prop :=
  ∀ s i, valid s i → ∀ b, b ≠ target s i → z s i b < z s i (target s i)

theorem uniform_strict {A O : Type*} {z : (ℕ → A) → ℕ → O → ℝ}
    {valid : (ℕ → A) → ℕ → Prop} {target : (ℕ → A) → ℕ → O}
    (h : UniformRealizes z valid target) : StrictRealizes z valid target := by
  obtain ⟨γ,hγ,hz⟩ := h
  intro s i hv b hb
  linarith [hz s i hv b hb]

theorem physicalRun_prefix {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (l : ℕ) :
    prefixMap (fun s => physicalRun M s l) := by
  induction l with
  | zero => intro s t i h; simp [physicalRun,h i le_rfl]
  | succ l ih =>
    intro s t i h
    by_cases hl : l < P.depth
    · simp only [physicalRun,dif_pos hl]
      apply M.block_prefix ⟨l,hl⟩
      intro j hj
      exact ih s t j (fun k hk => h k (hk.trans hj))
    · simpa only [physicalRun,dif_neg hl] using ih s t i h

theorem logits_prefix {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) : prefixMap (logits M) := by
  intro s t i h
  unfold logits
  rw [show physicalRun M s P.depth i = physicalRun M t P.depth i from
    physicalRun_prefix M P.depth s t i h]

-- C4 uses the existing pairwise margin bound. It is independent of
-- the number of competitors, including a singleton output alphabet.
theorem readout_gap {O : Type*} (r z : O → ℝ) (a b : O)
    (lam e c α β : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ α) (hβ : 0 ≤ β)
    (hg : β ≤ r a-r b)
    (h : ∀ y, |z y-(α*r y+c)| ≤ e) :
    lam*β-2*e ≤ z a-z b := by
  have hscale := mul_le_mul_of_nonneg_right hlam hβ
  have ha := abs_le.mp (h a)
  have hb := abs_le.mp (h b)
  have hmul := mul_le_mul_of_nonneg_left hg (hlam0.trans hlam)
  linarith only [hscale,hmul,ha.1,hb.2]

end
end LTIntRelease.LTabs.A11
