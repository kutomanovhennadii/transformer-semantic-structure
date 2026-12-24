/- Helper lemmas of Section 2.15 of the paper: the decomposition of the space of centered functions and the
choice of a finite family of text contexts. The statements of the paper are in `Section15.lean`. -/
import LTIntRelease.Chapter02.Section15.Definitions
import LTIntRelease.Chapter02.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w
set_option linter.unusedSectionVars false

/-! ### Joint contrasts (Proposition 206) -/

section Contrasts
variable {U V : Type*} [Fintype U] [Fintype V]

theorem mem_jointContrastSpace_iff (μ : U × V → ℝ) (ξ : U × V → ℝ) :
    ξ ∈ jointContrastSpace μ ↔ InH0 μ ξ := by
  constructor
  · rintro ⟨hc, ho⟩
    exact ⟨hc, fun g h hg hh =>
      ho (g + h) (Submodule.add_mem_sup (show g ∈ firstRolesSpace μ from hg)
        (show h ∈ secondRolesSpace μ from hh))⟩
  · rintro ⟨hc, ho⟩
    refine ⟨hc, ?_⟩
    intro g hg
    obtain ⟨g1, h1, g2, h2, rfl⟩ := Submodule.mem_sup.mp hg
    exact ho g1 g2 h1 h2

theorem jointContrastSpace_eq_H0sub (μ : U × V → ℝ) (hμ1 : ∑ x, μ x = 1) :
    jointContrastSpace μ = H0sub μ := by
  ext ξ
  rw [mem_jointContrastSpace_iff, inH0_iff μ hμ1]

theorem nonempty_of_sum_one (μ : U × V → ℝ) (h : ∑ x, μ x = 1) : Nonempty U ∧ Nonempty V := by
  have hne : Nonempty (U × V) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [Finset.univ_eq_empty] at h
  obtain ⟨x⟩ := hne
  exact ⟨⟨x.1⟩, ⟨x.2⟩⟩

/-- The kernel of a nonzero linear functional on `ι → ℝ` has codimension one. -/
theorem finrank_ker_functional {ι : Type*} [Fintype ι] (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ)
    (hx : φ x ≠ 0) : Module.finrank ℝ (LinearMap.ker φ) + 1 = Fintype.card ι := by
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨(t / φ x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- The linear functional `g ↦ ∑ w i * g i`. -/
def sumFunctional {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ i, w i * g i
  map_add' a b := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem sum_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (i0 : ι) :
    ∑ i, w i * (Pi.single i0 (1 : ℝ) : ι → ℝ) i = w i0 := by
  rw [Finset.sum_eq_single i0]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (mem_univ _) h

theorem finrank_centeredSpace (μ : U × V → ℝ) (x0 : U × V) (h0 : μ x0 ≠ 0) :
    Module.finrank ℝ (centeredSpace μ) + 1 = Fintype.card (U × V) := by
  classical
  have e : centeredSpace μ = LinearMap.ker (sumFunctional μ) := by
    ext g
    simp [centeredSpace, Centered, sumFunctional]
  rw [e]
  refine finrank_ker_functional (sumFunctional μ) (Pi.single x0 1) ?_
  have : sumFunctional μ (Pi.single x0 1) = μ x0 := sum_mul_single μ x0
  rw [this]
  exact h0

theorem sum_fst (μ : U × V → ℝ) (g1 : U → ℝ) :
    ∑ x : U × V, μ x * g1 x.1 = ∑ u, (∑ v, μ (u, v)) * g1 u := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_mul])

theorem sum_snd (μ : U × V → ℝ) (g2 : V → ℝ) :
    ∑ x : U × V, μ x * g2 x.2 = ∑ v, (∑ u, μ (u, v)) * g2 v := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_mul])

theorem finrank_firstRolesSpace [Nonempty U] [Nonempty V] (μ : U × V → ℝ) (hpos : ∀ x, 0 < μ x) :
    Module.finrank ℝ (firstRolesSpace μ) + 1 = Fintype.card U := by
  classical
  obtain ⟨u0⟩ := ‹Nonempty U›
  let φ : (U → ℝ) →ₗ[ℝ] ℝ := sumFunctional (fun u => ∑ v, μ (u, v))
  let emb : (U → ℝ) →ₗ[ℝ] (U × V → ℝ) := LinearMap.funLeft ℝ ℝ (Prod.fst : U × V → U)
  have hinj : Function.Injective emb :=
    LinearMap.funLeft_injective_of_surjective ℝ ℝ (Prod.fst : U × V → U) Prod.fst_surjective
  have hmap : firstRolesSpace μ = Submodule.map emb (LinearMap.ker φ) := by
    ext g
    constructor
    · rintro ⟨hc, g1, hg⟩
      refine ⟨g1, ?_, ?_⟩
      · show ∑ u, (∑ v, μ (u, v)) * g1 u = 0
        rw [← sum_fst]
        have hc' : ∑ x, μ x * g x = 0 := hc
        rw [← hc']
        exact Finset.sum_congr rfl (fun x _ => by rw [hg x])
      · funext x
        exact (hg x).symm
    · rintro ⟨g1, hk, rfl⟩
      have hk' : ∑ u, (∑ v, μ (u, v)) * g1 u = 0 := hk
      refine ⟨?_, g1, fun x => rfl⟩
      show ∑ x, μ x * g1 x.1 = 0
      rw [sum_fst]
      exact hk'
  have hdim : Module.finrank ℝ (firstRolesSpace μ) = Module.finrank ℝ (LinearMap.ker φ) := by
    rw [hmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective emb hinj (LinearMap.ker φ))).symm
  rw [hdim]
  refine finrank_ker_functional φ (Pi.single u0 1) ?_
  have : φ (Pi.single u0 1) = ∑ v, μ (u0, v) :=
    sum_mul_single (fun u => ∑ v, μ (u, v)) u0
  rw [this]
  exact (Finset.sum_pos (fun v _ => hpos (u0, v)) Finset.univ_nonempty).ne'

theorem finrank_secondRolesSpace [Nonempty U] [Nonempty V] (μ : U × V → ℝ) (hpos : ∀ x, 0 < μ x) :
    Module.finrank ℝ (secondRolesSpace μ) + 1 = Fintype.card V := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  let φ : (V → ℝ) →ₗ[ℝ] ℝ := sumFunctional (fun v => ∑ u, μ (u, v))
  let emb : (V → ℝ) →ₗ[ℝ] (U × V → ℝ) := LinearMap.funLeft ℝ ℝ (Prod.snd : U × V → V)
  have hinj : Function.Injective emb :=
    LinearMap.funLeft_injective_of_surjective ℝ ℝ (Prod.snd : U × V → V) Prod.snd_surjective
  have hmap : secondRolesSpace μ = Submodule.map emb (LinearMap.ker φ) := by
    ext g
    constructor
    · rintro ⟨hc, g2, hg⟩
      refine ⟨g2, ?_, ?_⟩
      · show ∑ v, (∑ u, μ (u, v)) * g2 v = 0
        rw [← sum_snd]
        have hc' : ∑ x, μ x * g x = 0 := hc
        rw [← hc']
        exact Finset.sum_congr rfl (fun x _ => by rw [hg x])
      · funext x
        exact (hg x).symm
    · rintro ⟨g2, hk, rfl⟩
      have hk' : ∑ v, (∑ u, μ (u, v)) * g2 v = 0 := hk
      refine ⟨?_, g2, fun x => rfl⟩
      show ∑ x, μ x * g2 x.2 = 0
      rw [sum_snd]
      exact hk'
  have hdim : Module.finrank ℝ (secondRolesSpace μ) = Module.finrank ℝ (LinearMap.ker φ) := by
    rw [hmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective emb hinj (LinearMap.ker φ))).symm
  rw [hdim]
  refine finrank_ker_functional φ (Pi.single v0 1) ?_
  have : φ (Pi.single v0 1) = ∑ u, μ (u, v0) :=
    sum_mul_single (fun v => ∑ u, μ (u, v)) v0
  rw [this]
  exact (Finset.sum_pos (fun u _ => hpos (u, v0)) Finset.univ_nonempty).ne'

theorem disjoint_first_second (μ : U × V → ℝ) (hpos : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) :
    Disjoint (firstRolesSpace μ) (secondRolesSpace μ) := by
  rw [Submodule.disjoint_def]
  intro g hg1 hg2
  have hneg : -g ∈ secondRolesSpace μ := Submodule.neg_mem _ hg2
  have := decomp_independent μ hpos hsum (g1 := g) (g2 := -g) (ξ := 0) hg1 hneg
    (Submodule.zero_mem (H0sub μ)) (by simp)
  exact this.1

theorem disjoint_sup_contrast (μ : U × V → ℝ) (hpos : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) :
    Disjoint (firstRolesSpace μ ⊔ secondRolesSpace μ) (jointContrastSpace μ) := by
  rw [Submodule.disjoint_def]
  intro g hg hH
  obtain ⟨g1, h1, g2, h2, rfl⟩ := Submodule.mem_sup.mp hg
  have hξ : -(g1 + g2) ∈ H0sub μ := by
    have := Submodule.neg_mem (jointContrastSpace μ) hH
    rwa [jointContrastSpace_eq_H0sub μ hsum] at this
  obtain ⟨e1, e2, -⟩ := decomp_independent μ hpos hsum (g1 := g1) (g2 := g2) (ξ := -(g1 + g2))
    h1 h2 hξ (by abel)
  rw [e1, e2]
  simp

theorem finrank_jointContrastSpace [Nonempty U] [Nonempty V] (μ : U × V → ℝ)
    (hpos : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) :
    Module.finrank ℝ (jointContrastSpace μ) = (Fintype.card U - 1) * (Fintype.card V - 1) := by
  rw [jointContrastSpace_eq_H0sub μ hsum]
  exact finrank_H0 μ (fun x => (hpos x).ne')

/-- The count of dimensions in the decomposition of the centered space. -/
theorem dim_arith (f1 f2 f3 fs fa fc A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (d1 : f1 + 1 = A) (d2 : f2 + 1 = B) (d3 : f3 = (A - 1) * (B - 1)) (d4 : fc + 1 = A * B)
    (s1 : fs = f1 + f2) (s2 : fa = fs + f3) : fa = fc := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at d3
  have e : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  rw [e] at d4
  subst d3
  have h1 : f1 = a := by omega
  have h2 : f2 = b := by omega
  subst h1 h2
  nlinarith

theorem sup_contrast_eq_centered [Nonempty U] [Nonempty V] (μ : U × V → ℝ)
    (hpos : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) :
    firstRolesSpace μ ⊔ secondRolesSpace μ ⊔ jointContrastSpace μ = centeredSpace μ := by
  have hle : firstRolesSpace μ ⊔ secondRolesSpace μ ⊔ jointContrastSpace μ ≤ centeredSpace μ := by
    refine sup_le (sup_le ?_ ?_) inf_le_left
    · intro g hg
      exact hg.1
    · intro g hg
      exact hg.1
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have d1 := finrank_firstRolesSpace μ hpos
  have d2 := finrank_secondRolesSpace μ hpos
  have d3 := finrank_jointContrastSpace μ hpos hsum
  have d4 := finrank_centeredSpace μ (Classical.arbitrary (U × V))
    (hpos (Classical.arbitrary (U × V))).ne'
  have s1 := Submodule.finrank_sup_add_finrank_inf_eq (firstRolesSpace μ) (secondRolesSpace μ)
  rw [disjoint_iff.mp (disjoint_first_second μ hpos hsum), finrank_bot] at s1
  have s2 := Submodule.finrank_sup_add_finrank_inf_eq
    (firstRolesSpace μ ⊔ secondRolesSpace μ) (jointContrastSpace μ)
  rw [disjoint_iff.mp (disjoint_sup_contrast μ hpos hsum), finrank_bot] at s2
  rw [Fintype.card_prod] at d4
  exact dim_arith (Module.finrank ℝ (firstRolesSpace μ)) (Module.finrank ℝ (secondRolesSpace μ))
    (Module.finrank ℝ (jointContrastSpace μ))
    (Module.finrank ℝ ↥(firstRolesSpace μ ⊔ secondRolesSpace μ))
    (Module.finrank ℝ ↥(firstRolesSpace μ ⊔ secondRolesSpace μ ⊔ jointContrastSpace μ))
    (Module.finrank ℝ (centeredSpace μ)) (Fintype.card U) (Fintype.card V)
    Fintype.card_pos Fintype.card_pos d1 d2 d3 d4 (by omega) (by omega)

/-- For a positive measure the inner product `⟨g, g⟩` vanishes only for `g = 0`. -/
theorem ip_self_eq_zero (μ : U × V → ℝ) (hpos : ∀ x, 0 < μ x) (g : U × V → ℝ)
    (h : ip μ g g = 0) : g = 0 := by
  have hnn : ∀ x ∈ (univ : Finset (U × V)), 0 ≤ μ x * g x * g x := fun x _ => by
    rw [mul_assoc]
    exact mul_nonneg (hpos x).le (mul_self_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
  funext x
  have hx := hall x (mem_univ x)
  rw [mul_assoc] at hx
  have := (mul_eq_zero.mp hx).resolve_left (hpos x).ne'
  exact mul_self_eq_zero.mp this

end Contrasts

/-! ### Finite separating system of text contexts (Proposition 212) -/

/-- Choice of a finite family of at most `∑ q, k_q (k_q - 1) / 2` elements that separates every
pair of distinct classes of every type, where `Sep q κ κ' c` says that `c` separates `κ`, `κ'`. -/
theorem separating_family {Q : Type*} [Fintype Q] {Cls : Q → Type*} [∀ q, Finite (Cls q)]
    {Ctx : Type*} (Sep : ∀ q, Cls q → Cls q → Ctx → Prop)
    (hsymm : ∀ q κ κ' c, Sep q κ κ' c → Sep q κ' κ c)
    (h : ∀ q κ κ', κ ≠ κ' → ∃ c, Sep q κ κ' c) :
    ∃ F : Finset Ctx, F.card ≤ ∑ q, Nat.card (Cls q) * (Nat.card (Cls q) - 1) / 2 ∧
      ∀ q κ κ', κ ≠ κ' → ∃ c ∈ F, Sep q κ κ' c := by
  classical
  haveI : ∀ q, Fintype (Cls q) := fun q => Fintype.ofFinite _
  have hpair : ∀ q, ∀ P ∈ (univ : Finset (Cls q)).powersetCard 2, ∃ c,
      ∀ κ ∈ P, ∀ κ' ∈ P, κ ≠ κ' → Sep q κ κ' c := by
    intro q P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP.2
    obtain ⟨c, hc⟩ := h q x y hxy
    refine ⟨c, fun κ hκ κ' hκ' hne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hκ hκ'
    rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
    · exact absurd rfl hne
    · exact hc
    · exact hsymm _ _ _ _ hc
    · exact absurd rfl hne
  choose sel hsel using hpair
  refine ⟨univ.biUnion (fun q =>
    ((univ : Finset (Cls q)).powersetCard 2).attach.image (fun P => sel q P.1 P.2)), ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun q _ => ?_))
    refine Finset.card_image_le.trans ?_
    exact le_of_eq (by rw [Finset.card_attach, Finset.card_powersetCard, Nat.choose_two_right,
      Finset.card_univ, Nat.card_eq_fintype_card])
  · intro q κ κ' hne
    have hP : ({κ, κ'} : Finset (Cls q)) ∈ (univ : Finset (Cls q)).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    refine ⟨sel q _ hP, ?_, (hsel q _ hP) κ (by simp) κ' (by simp) hne⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨q, mem_univ q, ⟨_, hP⟩, rfl⟩

/-- A quantity that is determined by the profile of a family of objects is a function of the profile. -/
theorem determined_decoder {α β γ : Type*} [Nonempty γ] (X : Set α) (prof : α → β) (cls : α → γ)
    (h : ∀ a ∈ X, ∀ a' ∈ X, prof a = prof a' → cls a = cls a') :
    ∃ dec : β → γ, ∀ a ∈ X, dec (prof a) = cls a := by
  classical
  refine ⟨fun b => if hb : ∃ a ∈ X, prof a = b then cls (Classical.choose hb) else
    Classical.arbitrary γ, fun a ha => ?_⟩
  have hb : ∃ a' ∈ X, prof a' = prof a := ⟨a, ha, rfl⟩
  dsimp only
  rw [dif_pos hb]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hb
  exact h _ h1 a ha h2

/-! ### The signature on the functions of three signs -/

/-- The constructors of the signature on the functions of three signs: the product of two functions, the
product of three functions, and the first of two functions. -/
inductive SignOp : Type
  | mul2 | mul3 | fst2
  deriving DecidableEq

namespace SignOp

/-- The arity of a constructor. -/
def arity : SignOp → ℕ
  | mul2 => 2
  | mul3 => 3
  | fst2 => 2

theorem arity_le_three (f : SignOp) : f.arity ≤ 3 := by cases f <;> decide

theorem arity_pos (f : SignOp) : 0 < f.arity := by cases f <;> decide

/-- The operation of a constructor on a tuple of functions of three signs. -/
def eval : ∀ f : SignOp, (Fin f.arity → (Fin 3 → Bool) → ℝ) → (Fin 3 → Bool) → ℝ
  | mul2, a => fun ω => a ⟨0, by decide⟩ ω * a ⟨1, by decide⟩ ω
  | mul3, a => fun ω => a ⟨0, by decide⟩ ω * a ⟨1, by decide⟩ ω * a ⟨2, by decide⟩ ω
  | fst2, a => a ⟨0, by decide⟩

end SignOp

/-- The signature with one type, the functions of three signs. -/
def signSig : P01.Signature Unit (fun _ : Unit => (Fin 3 → Bool) → ℝ) where
  Op := fun _ => SignOp
  arity := fun f => f.arity
  arg := fun _ _ => ()
  run := fun f a => some (SignOp.eval f a)

/-- The elementary functions: the sign of one of the three roles. -/
def signA0 : ∀ _ : Unit, Set ((Fin 3 → Bool) → ℝ) :=
  fun _ => {e | ∃ i : Fin 3, e = fun ω => sg (ω i)}

theorem acyclic_of_rank {Q : Type u} {C : Q → Type v} {S : P01.Signature.{u, v, w} Q C}
    {V : Q → Type}
    (formation : ∀ {q : Q}, V q → Option (Σ f : S.Op q, ∀ i, V (S.arg f i)))
    (ρ : (Σ q, V q) → ℕ) (h : ∀ a b, formationEdge S V formation a b → ρ a < ρ b) :
    P01.Acyclic (formationEdge S V formation) := by
  intro x hx
  have key : ∀ a b, Relation.TransGen (formationEdge S V formation) a b → ρ a < ρ b := by
    intro a b hab
    induction hab with
    | single e => exact h _ _ e
    | tail _ e ih => exact lt_trans ih (h _ _ e)
  exact lt_irrefl _ (key x x hx)

/-- The data of a term graph on the nodes `Fin n` over `signSig`: the constructor of each node, its
predecessors (the first `arity` of three), the value of each node. -/
structure SignSpec (n : ℕ) where
  /-- the constructor that forms the node, `none` for an elementary node. -/
  op : Fin n → Option SignOp
  /-- the predecessors of the node. -/
  pred : Fin n → Fin 3 → Fin n
  /-- the value of the node. -/
  val : Fin n → (Fin 3 → Bool) → ℝ
  /-- the predecessors have smaller numbers. -/
  pred_lt : ∀ v f, op v = some f →
    ∀ i : Fin f.arity, (pred v (Fin.castLE f.arity_le_three i)).val < v.val
  /-- the value of a formed node is the result of the constructor. -/
  val_formed : ∀ v f, op v = some f →
    SignOp.eval f (fun i => val (pred v (Fin.castLE f.arity_le_three i))) = val v
  /-- the value of an elementary node is the sign of one role. -/
  val_elem : ∀ v, op v = none → val v ∈ signA0 ()

namespace SignSpec
variable {n : ℕ} (T : SignSpec n)

/-- The predecessors of the node `v` formed by `f`. -/
def preds (f : SignOp) (v : Fin n) : Fin f.arity → Fin n :=
  fun i => T.pred v (Fin.castLE f.arity_le_three i)

/-- The formation of the nodes. -/
def formation {q : Unit} (v : Fin n) :
    Option (Σ f : signSig.Op q, ∀ _ : Fin (signSig.arity f), Fin n) :=
  (T.op v).map (fun g => ⟨g, T.preds g v⟩)

theorem formation_eq_some {q : Unit} {v : Fin n} {f : SignOp} {p : Fin f.arity → Fin n}
    (h : T.formation (q := q) v = some ⟨f, p⟩) : T.op v = some f ∧ p = T.preds f v := by
  unfold formation at h
  cases hop : T.op v with
  | none => rw [hop] at h; simp at h
  | some g =>
    rw [hop] at h
    simp only [Option.map_some', Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, hp⟩ := h
    exact ⟨rfl, (eq_of_heq hp).symm⟩

theorem edge_iff (a b : Σ _ : Unit, Fin n) :
    formationEdge signSig (fun _ : Unit => Fin n) T.formation a b ↔
      ∃ (f : SignOp) (i : Fin f.arity), T.op b.2 = some f ∧ T.preds f b.2 i = a.2 := by
  constructor
  · rintro ⟨f, p, hform, i, hi⟩
    obtain ⟨hop, hp⟩ := T.formation_eq_some hform
    subst hp
    exact ⟨f, i, hop, congrArg (fun x : Σ _ : Unit, Fin n => x.2) hi⟩
  · rintro ⟨f, i, hop, hu⟩
    refine ⟨f, T.preds f b.2, ?_, i, ?_⟩
    · unfold formation
      beta_reduce
      rw [hop]
      rfl
    · obtain ⟨a1, a2⟩ := a
      exact congrArg (Sigma.mk ()) hu

theorem edge_lt (a b : Σ _ : Unit, Fin n)
    (h : formationEdge signSig (fun _ : Unit => Fin n) T.formation a b) : a.2.val < b.2.val := by
  obtain ⟨f, i, hop, hu⟩ := (T.edge_iff a b).mp h
  rw [← hu]
  exact T.pred_lt b.2 f hop i

/-- The term graph of a specification. -/
def graph : TermGraph signSig signA0 where
  V := fun _ => Fin n
  finite := inferInstance
  formation := fun {q} v => T.formation (q := q) v
  value := fun {_} v => T.val v
  formed_value := by
    intro q v f p h
    obtain ⟨hop, hp⟩ := T.formation_eq_some h
    subst hp
    exact congrArg some (T.val_formed v f hop)
  elementary_value := by
    intro q v hno
    rcases hv : T.op v with _ | f
    · exact T.val_elem v hv
    · exact absurd ((T.edge_iff ⟨(), T.preds f v ⟨0, f.arity_pos⟩⟩ ⟨q, v⟩).mpr
        ⟨f, ⟨0, f.arity_pos⟩, hv, rfl⟩) (hno _)
  acyclic := acyclic_of_rank (fun {q} v => T.formation (q := q) v) (fun a => a.2.val) T.edge_lt

/-- The order of the node `v` of the graph is the rank `d` if `d` is zero at the elementary nodes and at
each formed node is one more than the rank of a predecessor of the largest rank. -/
theorem order_eq (d : Fin n → ℕ) (hnone : ∀ v, T.op v = none → d v = 0)
    (hsome : ∀ v f, T.op v = some f → ∃ i : Fin f.arity, d v = d (T.preds f v i) + 1 ∧
      ∀ j : Fin f.arity, d (T.preds f v j) ≤ d (T.preds f v i)) (v : Fin n) :
    T.graph.order ⟨(), v⟩ = d v := by
  haveI : Finite (Σ q, T.graph.V q) := T.graph.finite
  have hrank : IsRank T.graph.edge (fun a => d a.2) := by
    intro b
    constructor
    · intro hno
      rcases hv : T.op b.2 with _ | f
      · exact hnone _ hv
      · exact absurd ((T.edge_iff ⟨(), T.preds f b.2 ⟨0, f.arity_pos⟩⟩ b).mpr
          ⟨f, ⟨0, f.arity_pos⟩, hv, rfl⟩) (hno _)
    · rintro ⟨a, ha⟩
      obtain ⟨f, i, hop, -⟩ := (T.edge_iff a b).mp ha
      obtain ⟨i0, hd, hmax⟩ := hsome b.2 f hop
      refine ⟨⟨(), T.preds f b.2 i0⟩, (T.edge_iff _ _).mpr ⟨f, i0, hop, rfl⟩, hd, ?_⟩
      intro w hw
      obtain ⟨f', j, hop', hwj⟩ := (T.edge_iff w b).mp hw
      rw [hop] at hop'
      cases Option.some.inj hop'
      show d w.2 ≤ d (T.preds f b.2 i0)
      rw [← hwj]
      exact hmax j
  have := isRank_unique T.graph.acyclic T.graph.order_isRank hrank
  exact congrFun this ⟨(), v⟩

end SignSpec

/-! ### The three examples -/

/-- The graph of `(u v) w`: nodes `0, 1, 2` are the signs, node `3` is `u v`, node `4` is `(u v) w`. -/
def signTwoOp (v : Fin 5) : Option SignOp := if v.val < 3 then none else some .mul2

def signTwoPred (v : Fin 5) (j : Fin 3) : Fin 5 :=
  if v.val = 3 then (if j.val = 0 then 0 else 1)
  else if v.val = 4 then (if j.val = 0 then 3 else 2) else 0

def signTwoVal (v : Fin 5) (ω : Fin 3 → Bool) : ℝ :=
  if v.val = 0 then sg (ω 0) else if v.val = 1 then sg (ω 1) else if v.val = 2 then sg (ω 2)
  else if v.val = 3 then sg (ω 0) * sg (ω 1) else sg (ω 0) * sg (ω 1) * sg (ω 2)

theorem signTwo_pred_lt_aux :
    ∀ (v : Fin 5) (j : Fin 3), signTwoOp v ≠ none → (signTwoPred v j).val < v.val := by decide

theorem signTwo_val_formed (v : Fin 5) (f : SignOp) (hop : signTwoOp v = some f) :
    SignOp.eval f (fun i => signTwoVal (signTwoPred v (Fin.castLE f.arity_le_three i))) =
      signTwoVal v := by
  obtain ⟨k, hk⟩ := v
  have h1 : 3 ≤ k := by
    by_contra h
    simp [signTwoOp, show k < 3 by omega] at hop
  have h2 : f = .mul2 := by
    simp [signTwoOp, show ¬ k < 3 by omega] at hop
    exact hop.symm
  subst h2
  interval_cases k <;> rfl

theorem signTwo_val_elem (v : Fin 5) (hv : signTwoOp v = none) : signTwoVal v ∈ signA0 () := by
  obtain ⟨k, hk⟩ := v
  have h1 : k < 3 := by
    by_contra h
    simp [signTwoOp, h] at hv
  interval_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The term graph of `(u v) w`, formed by two binary constructors. -/
def signSpecTwo : SignSpec 5 where
  op := signTwoOp
  pred := signTwoPred
  val := signTwoVal
  pred_lt := fun v f hop i => signTwo_pred_lt_aux v _ (by rw [hop]; simp)
  val_formed := signTwo_val_formed
  val_elem := signTwo_val_elem

def signTwoRank (v : Fin 5) : ℕ := if v.val < 3 then 0 else v.val - 2

theorem signTwo_hnone (v : Fin 5) (hv : signTwoOp v = none) : signTwoRank v = 0 := by
  have h : v.val < 3 := by
    by_contra h
    simp [signTwoOp, h] at hv
  simp [signTwoRank, h]

theorem signTwo_hsome (v : Fin 5) (f : SignOp) (hop : signTwoOp v = some f) :
    ∃ i : Fin f.arity, signTwoRank v = signTwoRank (signSpecTwo.preds f v i) + 1 ∧
      ∀ j : Fin f.arity,
        signTwoRank (signSpecTwo.preds f v j) ≤ signTwoRank (signSpecTwo.preds f v i) := by
  have key : ∀ v : Fin 5, signTwoOp v ≠ none → signTwoOp v = some .mul2 := by decide
  have h2 : f = .mul2 := Option.some.inj (hop.symm.trans (key v (by rw [hop]; simp)))
  subst h2
  revert v
  decide

def signGraphTwo : TermGraph signSig signA0 := signSpecTwo.graph

def signNodeTwo : signGraphTwo.V () := (4 : Fin 5)

theorem signGraphTwo_value : signGraphTwo.value signNodeTwo = f3 := rfl

theorem signGraphTwo_order : signGraphTwo.order ⟨(), signNodeTwo⟩ = 2 :=
  (signSpecTwo.order_eq signTwoRank signTwo_hnone signTwo_hsome 4).trans (by decide)

/-- The graph of `u v w`: nodes `0, 1, 2` are the signs, node `3` is `u v w` formed by one ternary
constructor. -/
def signOneOp (v : Fin 4) : Option SignOp := if v.val < 3 then none else some .mul3

def signOnePred (v : Fin 4) (j : Fin 3) : Fin 4 :=
  if v.val = 3 then (if j.val = 0 then 0 else if j.val = 1 then 1 else 2) else 0

def signOneVal (v : Fin 4) (ω : Fin 3 → Bool) : ℝ :=
  if v.val = 0 then sg (ω 0) else if v.val = 1 then sg (ω 1) else if v.val = 2 then sg (ω 2)
  else sg (ω 0) * sg (ω 1) * sg (ω 2)

theorem signOne_pred_lt_aux :
    ∀ (v : Fin 4) (j : Fin 3), signOneOp v ≠ none → (signOnePred v j).val < v.val := by decide

theorem signOne_val_formed (v : Fin 4) (f : SignOp) (hop : signOneOp v = some f) :
    SignOp.eval f (fun i => signOneVal (signOnePred v (Fin.castLE f.arity_le_three i))) =
      signOneVal v := by
  have key : ∀ v : Fin 4, signOneOp v ≠ none → signOneOp v = some .mul3 := by decide
  have h2 : f = .mul3 := Option.some.inj (hop.symm.trans (key v (by rw [hop]; simp)))
  subst h2
  have h3 : v = 3 := by
    obtain ⟨k, hk⟩ := v
    have : 3 ≤ k := by
      by_contra h
      simp [signOneOp, show k < 3 by omega] at hop
    ext
    simp
    omega
  subst h3
  rfl

theorem signOne_val_elem (v : Fin 4) (hv : signOneOp v = none) : signOneVal v ∈ signA0 () := by
  obtain ⟨k, hk⟩ := v
  have h1 : k < 3 := by
    by_contra h
    simp [signOneOp, h] at hv
  interval_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The term graph of `u v w`, formed by one ternary constructor. -/
def signSpecOne : SignSpec 4 where
  op := signOneOp
  pred := signOnePred
  val := signOneVal
  pred_lt := fun v f hop i => signOne_pred_lt_aux v _ (by rw [hop]; simp)
  val_formed := signOne_val_formed
  val_elem := signOne_val_elem

def signOneRank (v : Fin 4) : ℕ := if v.val < 3 then 0 else 1

theorem signOne_hnone (v : Fin 4) (hv : signOneOp v = none) : signOneRank v = 0 := by
  have h : v.val < 3 := by
    by_contra h
    simp [signOneOp, h] at hv
  simp [signOneRank, h]

theorem signOne_hsome (v : Fin 4) (f : SignOp) (hop : signOneOp v = some f) :
    ∃ i : Fin f.arity, signOneRank v = signOneRank (signSpecOne.preds f v i) + 1 ∧
      ∀ j : Fin f.arity,
        signOneRank (signSpecOne.preds f v j) ≤ signOneRank (signSpecOne.preds f v i) := by
  have key : ∀ v : Fin 4, signOneOp v ≠ none → signOneOp v = some .mul3 := by decide
  have h2 : f = .mul3 := Option.some.inj (hop.symm.trans (key v (by rw [hop]; simp)))
  subst h2
  revert v
  decide

def signGraphOne : TermGraph signSig signA0 := signSpecOne.graph

def signNodeOne : signGraphOne.V () := (3 : Fin 4)

theorem signGraphOne_value : signGraphOne.value signNodeOne = f3 := rfl

theorem signGraphOne_order : signGraphOne.order ⟨(), signNodeOne⟩ = 1 :=
  (signSpecOne.order_eq signOneRank signOne_hnone signOne_hsome 3).trans (by decide)

/-- The graph of `S(u, v) = u` followed by `F(S, c) = S`: nodes `0, 1, 2` are the signs, node `3` is
`S(u, v) = u`, node `4` is `F(S, c) = S`. -/
def signFstOp (v : Fin 5) : Option SignOp := if v.val < 3 then none else some .fst2

def signFstPred (v : Fin 5) (j : Fin 3) : Fin 5 :=
  if v.val = 3 then (if j.val = 0 then 0 else 1)
  else if v.val = 4 then (if j.val = 0 then 3 else 2) else 0

def signFstVal (v : Fin 5) (ω : Fin 3 → Bool) : ℝ :=
  if v.val = 0 then sg (ω 0) else if v.val = 1 then sg (ω 1) else if v.val = 2 then sg (ω 2)
  else sg (ω 0)

theorem signFst_pred_lt_aux :
    ∀ (v : Fin 5) (j : Fin 3), signFstOp v ≠ none → (signFstPred v j).val < v.val := by decide

theorem signFst_val_formed (v : Fin 5) (f : SignOp) (hop : signFstOp v = some f) :
    SignOp.eval f (fun i => signFstVal (signFstPred v (Fin.castLE f.arity_le_three i))) =
      signFstVal v := by
  have key : ∀ v : Fin 5, signFstOp v ≠ none → signFstOp v = some .fst2 := by decide
  have h2 : f = .fst2 := Option.some.inj (hop.symm.trans (key v (by rw [hop]; simp)))
  subst h2
  obtain ⟨k, hk⟩ := v
  have h1 : 3 ≤ k := by
    by_contra h
    simp [signFstOp, show k < 3 by omega] at hop
  interval_cases k <;> rfl

theorem signFst_val_elem (v : Fin 5) (hv : signFstOp v = none) : signFstVal v ∈ signA0 () := by
  obtain ⟨k, hk⟩ := v
  have h1 : k < 3 := by
    by_contra h
    simp [signFstOp, h] at hv
  interval_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The term graph of `S(u, v) = u` followed by `F(S, c) = S`, formed by two binary constructors. -/
def signSpecFst : SignSpec 5 where
  op := signFstOp
  pred := signFstPred
  val := signFstVal
  pred_lt := fun v f hop i => signFst_pred_lt_aux v _ (by rw [hop]; simp)
  val_formed := signFst_val_formed
  val_elem := signFst_val_elem

theorem signFst_hnone (v : Fin 5) (hv : signFstOp v = none) : signTwoRank v = 0 := by
  have h : v.val < 3 := by
    by_contra h
    simp [signFstOp, h] at hv
  simp [signTwoRank, h]

theorem signFst_hsome (v : Fin 5) (f : SignOp) (hop : signFstOp v = some f) :
    ∃ i : Fin f.arity, signTwoRank v = signTwoRank (signSpecFst.preds f v i) + 1 ∧
      ∀ j : Fin f.arity,
        signTwoRank (signSpecFst.preds f v j) ≤ signTwoRank (signSpecFst.preds f v i) := by
  have key : ∀ v : Fin 5, signFstOp v ≠ none → signFstOp v = some .fst2 := by decide
  have h2 : f = .fst2 := Option.some.inj (hop.symm.trans (key v (by rw [hop]; simp)))
  subst h2
  revert v
  decide

def signGraphFst : TermGraph signSig signA0 := signSpecFst.graph

def signNodeFst : signGraphFst.V () := (4 : Fin 5)

theorem signGraphFst_value : signGraphFst.value signNodeFst = f1 := rfl

theorem signGraphFst_order : signGraphFst.order ⟨(), signNodeFst⟩ = 2 :=
  (signSpecFst.order_eq signTwoRank signFst_hnone signFst_hsome 4).trans (by decide)

end

end LTIntRelease.LTInt.Ch2
