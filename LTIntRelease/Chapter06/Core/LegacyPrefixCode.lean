/- Formation and reuse of semantic structures.
Related numbered paper statements: 464. -/
import LTIntRelease.Chapter06.Core.LegacyCausalSlots

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {n l d : ℕ}

def semanticHistogram (i : ℕ) (u : ℕ → Fin l) : V l :=
  semanticMean i (fun j => Pi.single (u j) 1)

theorem semantic_hist_support (i : ℕ) (u : ℕ → Fin l) (b : Fin l) :
    0 < semanticHistogram i u b ↔ ∃ j ≤ i, u j = b := by
  have hp := one_div_pos.mpr (Hardy.N_pos i)
  simp only [semanticHistogram,semanticMean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply]
  constructor
  · intro h
    by_contra! hne
    have hz : (∑ j ∈ Hardy.mask i, 1/Hardy.N i * (if b = u j then (1:ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        simp [(hne j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj)).symm])
    exact (ne_of_gt h) hz
  · rintro ⟨j,hj,rfl⟩
    apply Finset.sum_pos'
    · intros; split <;> simp [le_of_lt (Hardy.N_pos i)]
    · exact ⟨j,by simp [Hardy.mask,Nat.lt_succ_iff,hj],by simpa using hp⟩

/- Paper statement 464 (partial). -/
theorem semantic_separating_mean (i : Fin n → ℕ) (u : Fin n → ℕ → Fin l)
    (hs : ∀ p p', (∀ b, (∃ j ≤ i p, u p j = b) ↔ (∃ j ≤ i p', u p' j = b)) → p = p') :
    ∃ c : V l, Function.Injective
      (fun p => ∑ j ∈ Hardy.mask (i p), (1 / Hardy.N (i p)) * c (u p j)) := by
  let X := fun p => semanticHistogram (i p) (u p)
  have hx : Function.Injective X := by
    intro p p' h
    apply hs
    intro b
    rw [← semantic_hist_support,← semantic_hist_support]
    exact iff_of_eq (congrArg (fun z : V l => 0 < z b) h)
  obtain ⟨t,_,ht⟩ := LTIntRelease.LTabs.A11.bounded_projection X hx
  let c : V l := fun b => (t:ℝ)^b.val
  have h : ∀ p, LTIntRelease.LTabs.A11.linearProjection (t:ℝ) (X p) =
      ∑ j ∈ Hardy.mask (i p), (1 / Hardy.N (i p)) * c (u p j) := by
    intro p
    simp only [LTIntRelease.LTabs.A11.linearProjection,X,semanticHistogram,semanticMean,
      Finset.sum_apply,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [Pi.single_apply,c,mul_comm]
  exact ⟨c,fun p p' he => ht ((h p).trans (he.trans (h p').symm))⟩

def semanticScalarIn (b : Fin d) : V 1 →ₗ[ℝ] V d :=
  semanticInsert ⟨fun _ => b,fun _ _ _ => Subsingleton.elim _ _⟩

def semanticScalarOut (b : Fin d) : V d →ₗ[ℝ] V 1 :=
  semanticSelect ⟨fun _ => b,fun _ _ _ => Subsingleton.elim _ _⟩

theorem semantic_scalar_insert (b : Fin d) (y : V 1) :
    semanticScalarIn b y = Pi.single b (y 0) := by
  funext c
  simp [semanticScalarIn,semanticInsert,Finset.sum_apply,Pi.single_apply]

def semanticEmbed (a b : Fin d) : V d := Pi.single a 1 + Pi.single b 1

theorem semantic_embedding_norm (a b : Fin d) (hab : a ≠ b) :
    semanticVectorSquare (semanticEmbed a b) = 2 := by
  have he : ∀ c, (semanticEmbed a b c)^2 =
      (Pi.single a (1:ℝ) : V d) c + (Pi.single b (1:ℝ) : V d) c := by
    intro c
    by_cases h : c = a
    · subst c; simp [semanticEmbed,Pi.single_apply,hab]
    · simp [semanticEmbed,Pi.single_apply,h]
  norm_num [semanticVectorSquare,he,Finset.sum_add_distrib,Pi.single_apply]

/- Paper statement 464 (partial). -/
theorem semantic_bos_position (a b : Fin d) (t : ℕ → Fin d)
    (ha : ∀ j, a ≠ t j) (ht : ∀ j, j ≠ 0 → t j ≠ t 0)
    (eps : ℝ) (he : 0 < eps) (i : ℕ) :
    let L := (Real.sqrt (2/(d:ℝ)+eps)) • semanticScalarOut (t 0)
    semanticScalarIn b (semanticMean i
      (fun j => L (semanticNorm eps he (semanticEmbed a (t j))))) =
      Pi.single b (1/Hardy.N i) := by
  intro L
  have hv : ∀ j c, L (semanticNorm eps he (semanticEmbed a (t j))) c =
      if j = 0 then 1 else 0 := by
    intro j c
    change Real.sqrt (2/(d:ℝ)+eps) *
      semanticNorm eps he (semanticEmbed a (t j)) (t 0) = _
    rw [semanticNorm,rms_eval,one_mul,Fintype.card_fin]
    have hh := semantic_embedding_norm a (t j) (ha j)
    unfold semanticVectorSquare at hh
    rw [hh]
    have hp : 0 < Real.sqrt (2/(d:ℝ)+eps) := by positivity
    by_cases h : j = 0
    · subst j
      simp [semanticEmbed,Pi.single_apply,(ha 0).symm,hp.ne']
    · simp [semanticEmbed,Pi.single_apply,(ha 0).symm,(ht j h).symm,h]
  rw [semantic_single_mean i 0 (Nat.zero_le _) _ (by
    intro j _ hj; funext c; simp [hv,hj]),semantic_scalar_insert]
  simp [hv]

end

end LTIntRelease.LTInt.P05

