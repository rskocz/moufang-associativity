import MoufangAssoc.Defs
import MoufangAssoc.Nuclear
import MoufangAssoc.Affine
import MoufangAssoc.CheinAndEquality
import MoufangAssoc.Quotients
import MoufangAssoc.Paige
import MoufangAssoc.Triality
import MoufangAssoc.TrialityChein

/-!
# Theorem 1: Resolution of Ahmadidelir's Conjecture (Assembling the Full Proof)

This module assembles the unconditional results proved in:
- `MoufangAssoc.Defs` (Section 1: Bruck's Lemma VII.4.3, Lemma 1 half-size counting, quotient monotonicity)
- `MoufangAssoc.Quotients` (Section 1.2 + Bruck's Theorem VII.2.1 + Section 2: minimal nonassociative
  quotients, monolith existence, and unconditional `nuclear_monolith_to_NuclearExtension`)
- `MoufangAssoc.Nuclear` (Section 2: Proposition 2, nuclear monoliths — 100% unconditional, no `[NV]` needed)
- `MoufangAssoc.AffineTransport` & `MoufangAssoc.Affine` (Section 3: Lemma 4 transport, Lemma 5 half-coset,
  Proposition 3 affine bound, Corollary 6 strictness for `N(Q) = {1}`)
- `MoufangAssoc.Triality` (Section 4: reduced triality finiteness, `M ∩ U = ℳ(U)`, finite characteristically
  simple structure theorems, and `abelian_monolith_to_AffineExtension`)
- `MoufangAssoc.Paige` (Section 5.1: Zorn split octonions, `PaigeSimple F` = `M(q)`, `PaigeExt F` = `M(q).2`,
  and unconditional strict half-size bounds for all finite fields including `q = 2`)
- `MoufangAssoc.TrialityChein` (Section 5.2: nonabelian group monolith → varying triality → uniform
  dichotomy → 4-block `H(p)`/`K(p)` → `nonabelian_group_monolith_to_Chein`)
- `MoufangAssoc.CheinAndEquality` (Sections 5–6: Chein bound + strictness, pointwise-commuting automorphism
  lemma, triality Chein table, Section 6 `Q / N(Q) ≅ C_2^3` characterization, and explicit 16-element
  extremizer `M(D_8, 2)`)

and proves `minimalQuotientStructure_of_GZ` **from the precise published statements of
Grishkov–Zavarnitsine (`[GZ]`, arXiv:0709.2696) alone**, packaged in `GZPublishedInputs` (zero global
`axiom`s).

Headline theorems:
- `minimalQuotientStructure_of_GZ`: derives `Nonempty (MinimalQuotientStructure Q)` from `GZPublishedInputs`.
- `ahmadidelir_conjecture_bound_of_GZ`: `assocProb Q ≤ 43 / 64` and index-8 equality criterion from `GZPublishedInputs`.
- `ahmadidelir_conjecture_equality_of_GZ`: `assocProb Q = 43 / 64` implies `Q / N(Q) ≅ C_2^3` from `GZPublishedInputs`.
- `ahmadidelir_conjecture_converse`: unconditional converse (`Q / N(Q) ≅ C_2^3` implies `assocProb Q = 43 / 64`).
- `ahmadidelir_sharpness`: unconditional witness `ExtremalLoop16 = M(D_8, 2)` of order 16 achieving `43 / 64`.
-/

namespace MoufangAssoc

/-- Isomorphism of Moufang loops. -/
structure LoopEquiv (Q₁ Q₂ : Type*) [MoufangLoop Q₁] [MoufangLoop Q₂] extends Q₁ ≃ Q₂ where
  map_mul' : ∀ a b : Q₁, toEquiv (a * b) = toEquiv a * toEquiv b

namespace LoopEquiv

variable {Q₁ Q₂ : Type*} [MoufangLoop Q₁] [MoufangLoop Q₂]

theorem assocProb_eq (e : LoopEquiv Q₁ Q₂) [Fintype Q₁] [Fintype Q₂] :
    assocProb Q₁ = assocProb Q₂ := by
  have h1 := (assocProb_le_of_surjective e.toEquiv e.map_mul' e.toEquiv.surjective).1
  have hinv_mul : ∀ x y : Q₂, e.toEquiv.symm (x * y) = e.toEquiv.symm x * e.toEquiv.symm y := by
    intro x y
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_mul', e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
  have h2 := (assocProb_le_of_surjective e.toEquiv.symm hinv_mul e.toEquiv.symm.surjective).1
  exact le_antisymm h1 h2

theorem map_one (e : LoopEquiv Q₁ Q₂) : e.toEquiv 1 = 1 := by
  have h : e.toEquiv 1 * e.toEquiv 1 = e.toEquiv 1 * 1 := by
    rw [← e.map_mul', MoufangLoop.one_mul, MoufangLoop.mul_one]
  exact mul_left_cancel h

theorem nucleus_eq_singleton_iff (e : LoopEquiv Q₁ Q₂) :
    Nucleus Q₁ = {1} ↔ Nucleus Q₂ = {1} := by
  have hmem : ∀ x : Q₁, e.toEquiv x ∈ Nucleus Q₂ ↔ x ∈ Nucleus Q₁ := by
    intro x
    constructor
    · intro hx y z
      apply e.toEquiv.injective
      change e.toEquiv ((x * y) * z) = e.toEquiv (x * (y * z))
      rw [e.map_mul', e.map_mul', e.map_mul', e.map_mul']
      exact hx (e.toEquiv y) (e.toEquiv z)
    · intro hx y' z'
      rcases e.toEquiv.surjective y' with ⟨y, rfl⟩
      rcases e.toEquiv.surjective z' with ⟨z, rfl⟩
      have h := congrArg e.toEquiv (hx y z)
      show (e.toEquiv x * e.toEquiv y) * e.toEquiv z = e.toEquiv x * (e.toEquiv y * e.toEquiv z)
      rw [← e.map_mul', ← e.map_mul', ← e.map_mul', ← e.map_mul']
      exact h
  constructor
  · intro h1
    ext y
    rcases e.toEquiv.surjective y with ⟨x, rfl⟩
    simp only [Set.mem_singleton_iff, hmem]
    rw [h1, Set.mem_singleton_iff]
    exact ⟨fun hx => by rw [hx, e.map_one], fun hx => e.toEquiv.injective (hx.trans e.map_one.symm)⟩
  · intro h2
    ext x
    simp only [Set.mem_singleton_iff, ← hmem]
    rw [h2, Set.mem_singleton_iff]
    exact ⟨fun hx => e.toEquiv.injective (hx.trans e.map_one.symm), fun hx => by rw [hx, e.map_one]⟩

theorem strict_half_bound (e : LoopEquiv Q₁ Q₂) [Fintype Q₁] [Fintype Q₂]
    (h2 : ∀ x y : Q₂, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) < Fintype.card Q₂) :
    ∀ x y : Q₁, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) < Fintype.card Q₁ := by
  classical
  intro x y hproper
  have hmem : ∀ z : Q₁, z ∈ S_xy x y ↔ e.toEquiv z ∈ S_xy (e.toEquiv x) (e.toEquiv y) := fun z => by
    simp only [S_xy, Set.mem_setOf_eq, Assoc]
    constructor
    · intro h
      have := congrArg e.toEquiv h
      simpa [e.map_mul'] using this
    · intro h
      apply e.toEquiv.injective
      simpa [e.map_mul'] using h
  have hproper2 : S_xy (e.toEquiv x) (e.toEquiv y) ≠ Set.univ := by
    intro huniv; apply hproper; ext z
    simp only [Set.mem_univ, iff_true]
    rw [hmem z, huniv]; trivial
  have hcard_eq : cardSet (S_xy x y) = cardSet (S_xy (e.toEquiv x) (e.toEquiv y)) := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    refine Finset.card_bij (fun z _ => e.toEquiv z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hmem z).mp hz
    · intro z₁ _ z₂ _ h; exact e.toEquiv.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨e.toEquiv.symm w, ?_, e.toEquiv.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmem, e.toEquiv.apply_symm_apply]; exact hw
  rw [hcard_eq, Fintype.card_congr e.toEquiv]
  exact h2 (e.toEquiv x) (e.toEquiv y) hproper2

end LoopEquiv

/-- The four structural possibilities for a minimal nonassociative quotient `Qbar` of a finite
nonassociative Moufang loop, following Grishkov–Zavarnitsine `[GZ]` (Sections 2, 3, 5.1, 5.2):
1. `nuclear`: nuclear elementary abelian monolith `A ⊆ N(Qbar)` with `Qbar / A` a group (Section 2).
2. `affine`: elementary abelian monolith `A ⊈ N(Qbar)` with `N(Qbar) = {1}` (Section 3 + Corollary 6).
3. `paige`: Paige simple loop `M(q)` or `M(q).2`, satisfying the strict half-size bound
   `2 * |S_{x,y}| < |Qbar|` for all proper `S_{x,y}` (Section 5.1; cf. `paige_odd_bound`,
   `paige_even_bound`, `paige_q2_zero_bound`).
4. `chein`: nonassociative Chein loop `M(P, 2)` with `N(Qbar) = {1}` (Section 5.2). -/
inductive MinimalQuotientCase.{u} (Qbar : Type u) [MoufangLoop Qbar] [Fintype Qbar] : Type (u + 1)
  | nuclear
      (G : Type u) [Group G] [Fintype G]
      (p : ℕ) [Fact p.Prime]
      (A : Type u) [AddCommGroup A] [Module (ZMod p) A]
      (E : NuclearExtension Qbar G p A) :
      MinimalQuotientCase Qbar
  | affine
      (G : Type u) [Group G] [Fintype G]
      (p : ℕ) [Fact p.Prime]
      (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
      (E : AffineExtension Qbar G p V)
      (hnotnuc : ¬ ∀ w : V, E.e.symm (1, w) ∈ Nucleus Qbar)
      (hN1 : Nucleus Qbar = {1}) :
      MinimalQuotientCase Qbar
  | paige
      (hstrict : ∀ x y : Qbar, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) < Fintype.card Qbar) :
      MinimalQuotientCase Qbar
  | chein
      (P : Type u) [Group P] [Fintype P]
      (hnonab : ¬ ∀ a b : P, a * b = b * a)
      (iso : LoopEquiv Qbar (CheinLoop P))
      (hN1 : Nucleus Qbar = {1}) :
      MinimalQuotientCase Qbar

/-- **Explicit Grishkov–Zavarnitsine (`[GZ]`) structural hypothesis** for a finite nonassociative
Moufang loop `Q`: `Q` admits a finite nonassociative quotient `Qbar` falling into one of the four
cases of `MinimalQuotientCase`. Packaged as an explicit hypothesis structure (zero global axioms). -/
structure MinimalQuotientStructure.{u} (Q : Type u) [MoufangLoop Q] [Fintype Q] : Type (u + 1) where
  Qbar : Type u
  instLoop : MoufangLoop Qbar
  instFin : Fintype Qbar
  nonassoc : ¬ @IsAssociative Qbar instLoop
  π : Q → Qbar
  π_mul : ∀ a b : Q, π (a * b) = @HMul.hMul Qbar Qbar Qbar (@instHMul Qbar instLoop.toMul) (π a) (π b)
  π_surj : Function.Surjective π
  case : @MinimalQuotientCase Qbar instLoop instFin

/-- Helper: any finite associative commutative Moufang loop of order 8 and exponent 2 is isomorphic
to `(Fin 3 → ZMod 2, +)`. -/
theorem equiv_C2_3_of_order_eight_exp_two {H : Type*} [MoufangLoop H] [Fintype H]
    (hcard : Fintype.card H = 8)
    (hexp2 : ∀ u : H, u * u = 1)
    (hcomm : ∀ u v : H, u * v = v * u)
    (hassoc : IsAssociative H) :
    ∃ φ : H ≃ (Fin 3 → ZMod 2), ∀ a b : H, φ (a * b) = φ a + φ b := by
  classical
  have hone_ne : ∀ u v : H, u * v = 1 ↔ u = v := fun u v => by
    constructor
    · intro h
      have := congrArg (· * v) h
      rw [hassoc, hexp2, MoufangLoop.mul_one, MoufangLoop.one_mul] at this
      exact this
    · rintro rfl; exact hexp2 u
  have ha_ex : ∃ a : H, a ≠ 1 := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset H) ⊆ {1} := fun x _ => by simp [h x]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard, Finset.card_singleton] at hle; omega
  rcases ha_ex with ⟨a, ha1⟩
  have hb_ex : ∃ b : H, b ≠ 1 ∧ b ≠ a := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset H) ⊆ {1, a} := fun x _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx : x = 1
      · exact Or.inl hx
      · exact Or.inr (h x hx)
    have hle := Finset.card_le_card hsub
    have hle2 : ({1, a} : Finset H).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hcard] at hle; omega
  rcases hb_ex with ⟨b, hb1, hba⟩
  have hc_ex : ∃ c : H, c ≠ 1 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ a * b := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset H) ⊆ {1, a, b, a * b} := fun x _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = 1; · exact Or.inl h1
      by_cases h2 : x = a; · exact Or.inr (Or.inl h2)
      by_cases h3 : x = b; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (h x h1 h2 h3)))
    have hle := Finset.card_le_card hsub
    have hle4 : ({1, a, b, a * b} : Finset H).card ≤ 4 := by
      calc ({1, a, b, a * b} : Finset H).card
          ≤ ({a, b, a * b} : Finset H).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b, a * b} : Finset H).card + 1 + 1 := by linarith [Finset.card_insert_le a {b, a * b}]
        _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := b) (b := a * b)]
        _ = 4 := by norm_num
    rw [Finset.card_univ, hcard] at hle; omega
  rcases hc_ex with ⟨c, hc1, hca, hcb, hcab⟩
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  let bit (x : H) (t : ZMod 2) : H := if t = 0 then 1 else x
  have hbit_add : ∀ (x : H) (s t : ZMod 2), bit x (s + t) = bit x s * bit x t := by
    intro x s t
    rcases hz2 s with rfl | rfl <;> rcases hz2 t with rfl | rfl
    · simp [bit, MoufangLoop.one_mul]
    · simp [bit, MoufangLoop.one_mul]
    · simp [bit, MoufangLoop.mul_one]
    · simp [bit, h11, hexp2]
  let ψ : (Fin 3 → ZMod 2) → H := fun v => (bit a (v 0) * bit b (v 1)) * bit c (v 2)
  have hψ_add : ∀ u v : Fin 3 → ZMod 2, ψ (u + v) = ψ u * ψ v := by
    intro u v
    simp only [ψ, Pi.add_apply, hbit_add]
    set a1 := bit a (u 0); set a2 := bit a (v 0)
    set b1 := bit b (u 1); set b2 := bit b (v 1)
    set c1 := bit c (u 2); set c2 := bit c (v 2)
    have h4 : ∀ p q r s : H, (p * q) * (r * s) = (p * r) * (q * s) := fun p q r s => by
      calc (p * q) * (r * s) = p * (q * (r * s)) := hassoc p q (r * s)
        _ = p * ((q * r) * s) := by rw [← hassoc q r s]
        _ = p * ((r * q) * s) := by rw [hcomm q r]
        _ = p * (r * (q * s)) := by rw [hassoc r q s]
        _ = (p * r) * (q * s) := (hassoc p r (q * s)).symm
    rw [h4 a1 a2 b1 b2, h4 (a1 * b1) (a2 * b2) c1 c2]
  have hψ_ker : ∀ v : Fin 3 → ZMod 2, ψ v = 1 → v = 0 := by
    intro v hv
    have hprod : (bit a (v 0) * bit b (v 1)) * bit c (v 2) = 1 := hv
    rcases hz2 (v 0) with h0 | h0 <;> rcases hz2 (v 1) with h1 | h1 <;> rcases hz2 (v 2) with h2 | h2
    · ext i; fin_cases i <;> assumption
    · simp [bit, h0, h1, h2, MoufangLoop.one_mul] at hprod; exact absurd hprod hc1
    · simp [bit, h0, h1, h2, MoufangLoop.one_mul, MoufangLoop.mul_one] at hprod; exact absurd hprod hb1
    · simp [bit, h0, h1, h2, MoufangLoop.one_mul] at hprod
      exact absurd ((hone_ne b c).mp hprod).symm hcb
    · simp [bit, h0, h1, h2, MoufangLoop.mul_one] at hprod; exact absurd hprod ha1
    · simp [bit, h0, h1, h2, MoufangLoop.mul_one] at hprod
      exact absurd ((hone_ne a c).mp hprod).symm hca
    · simp [bit, h0, h1, h2, MoufangLoop.mul_one] at hprod
      exact absurd ((hone_ne a b).mp hprod).symm hba
    · simp [bit, h0, h1, h2] at hprod
      exact absurd ((hone_ne (a * b) c).mp hprod).symm hcab
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    have h0 : ψ (u + v) = 1 := by rw [hψ_add, huv, hexp2]
    have hsum := hψ_ker (u + v) h0
    ext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have h2z : ∀ t : ZMod 2, t + t = 0 := by decide
    have := congrArg (· + v i) hi
    simpa [add_assoc, h2z] using this
  have hcard_F23 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [hcard_F23, hcard]⟩
  let e := Equiv.ofBijective ψ hψ_bij
  refine ⟨e.symm, fun x y => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change x * y = ψ (e.symm x + e.symm y)
  rw [hψ_add]
  change x * y = e (e.symm x) * e (e.symm y)
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- **Theorem 1 (Main Bound & Equality Index)**:
Let `Q` be a finite nonassociative Moufang loop admitting the Grishkov–Zavarnitsine minimal
quotient decomposition `H : MinimalQuotientStructure Q`. Then:
1. `assocProb Q ≤ 43 / 64`.
2. If `assocProb Q = 43 / 64`, then `8 * cardSet (Nucleus Q) = Fintype.card Q`. -/
theorem ahmadidelir_conjecture_bound {Q : Type*} [MoufangLoop Q] [Fintype Q]
    (H : MinimalQuotientStructure Q) :
    assocProb Q ≤ 43 / 64 ∧
      (assocProb Q = 43 / 64 → 8 * cardSet (Nucleus Q) = Fintype.card Q) := by
  letI : MoufangLoop H.Qbar := H.instLoop
  letI : Fintype H.Qbar := H.instFin
  have hlift := assocProb_le_of_surjective H.π H.π_mul H.π_surj
  cases hcase : H.case with
  | nuclear G p A E =>
    have hprop := E.prop_nuclear H.nonassoc
    refine ⟨le_trans hlift.1 hprop.2.1, fun heq => ?_⟩
    have hqbar_eq : assocProb H.Qbar = 43 / 64 := le_antisymm hprop.2.1 (heq ▸ hlift.1)
    have hidx_qbar : 8 * cardSet (Nucleus H.Qbar) = Fintype.card H.Qbar := hprop.2.2 hqbar_eq
    have hker_nuc : ∀ x : Q, H.π x ∈ Nucleus H.Qbar ↔ x ∈ Nucleus Q :=
      (hlift.2 (heq.trans hqbar_eq.symm)).2
    -- Lift index 8 from Qbar to Q via constant fiber size |ker π|
    classical
    have hone : H.π 1 = 1 := by
      have h : H.π 1 * H.π 1 = H.π 1 * 1 := by
        rw [← H.π_mul, MoufangLoop.one_mul, MoufangLoop.mul_one]
      exact mul_left_cancel h
    set K := Finset.univ.filter (fun k : Q => H.π k = 1)
    have hfiber : ∀ q' : H.Qbar, (Finset.univ.filter (fun x : Q => H.π x = q')).card = K.card := by
      intro q'
      rcases H.π_surj q' with ⟨x0, rfl⟩
      have hbij : Finset.univ.filter (fun x : Q => H.π x = H.π x0) = K.image (x0 * ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, K]
        constructor
        · intro hy
          refine ⟨x0⁻¹ * y, ?_, mul_inv_cancel_left x0 y⟩
          have h1 := H.π_mul x0 (x0⁻¹ * y)
          rw [mul_inv_cancel_left, hy] at h1
          exact mul_left_cancel (x := H.π x0) (by rw [MoufangLoop.mul_one]; exact h1.symm)
        · rintro ⟨k, hk, rfl⟩
          rw [H.π_mul, hk, MoufangLoop.mul_one]
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
    have hcard_Q : Fintype.card Q = K.card * Fintype.card H.Qbar := by
      have h' : (∑ b : H.Qbar, (Finset.univ.filter (fun a : Q => H.π a = b)).card) =
          Fintype.card Q := by
        rw [← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro b1 _ b2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [← h']
      simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hcard_NQ : cardSet (Nucleus Q) = K.card * cardSet (Nucleus H.Qbar) := by
      rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
      set Nbar := Finset.univ.filter (fun b : H.Qbar => b ∈ Nucleus H.Qbar)
      have hdecomp : (Finset.univ.filter (fun a : Q => a ∈ Nucleus Q)).card =
          ∑ b ∈ Nbar, (Finset.univ.filter (fun a : Q => H.π a = b)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Nbar]
          constructor
          · intro ha; exact ⟨H.π a, (hker_nuc a).mpr ha, rfl⟩
          · rintro ⟨b, hb, rfl⟩; exact (hker_nuc a).mp hb
        · intro b1 _ b2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hdecomp]
      simp_rw [hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcard_Q, hcard_NQ]
    calc 8 * (K.card * cardSet (Nucleus H.Qbar))
        = K.card * (8 * cardSet (Nucleus H.Qbar)) := by ring
      _ = K.card * Fintype.card H.Qbar := by rw [hidx_qbar]
  | affine G p V E hnotnuc hN1 =>
    have hlt : assocProb H.Qbar < 43 / 64 := E.cor_strict hnotnuc hN1
    exact ⟨le_trans hlift.1 (le_of_lt hlt), fun heq => absurd (heq ▸ hlift.1) (not_le_of_gt hlt)⟩
  | paige hstrict =>
    have hlt : assocProb H.Qbar < 43 / 64 := half_size_counting_strict H.nonassoc hstrict
    exact ⟨le_trans hlift.1 (le_of_lt hlt), fun heq => absurd (heq ▸ hlift.1) (not_le_of_gt hlt)⟩
  | chein P hnonab iso hN1 =>
    have hN1_chein : Nucleus (CheinLoop P) = {1} := iso.nucleus_eq_singleton_iff.mp hN1
    have hlt : assocProb H.Qbar < 43 / 64 := by
      rw [iso.assocProb_eq]
      exact (CheinLoop.chein_assocProb_le hnonab).2 hN1_chein
    exact ⟨le_trans hlift.1 (le_of_lt hlt), fun heq => absurd (heq ▸ hlift.1) (not_le_of_gt hlt)⟩

/-- **Theorem 1 (Equality Characterization `Q / N(Q) ≅ C_2^3`)**:
If `assocProb Q = 43 / 64` (under `H : MinimalQuotientStructure Q`), then any quotient `Q_N` of `Q`
by `Nucleus Q` is isomorphic to `C_2^3 = (Fin 3 → ZMod 2)`. -/
theorem ahmadidelir_conjecture_equality {Q Q_N : Type*} [MoufangLoop Q] [Fintype Q]
    [MoufangLoop Q_N] [Fintype Q_N]
    (H : MinimalQuotientStructure Q)
    (qN : Q → Q_N)
    (hqN_mul : ∀ a b, qN (a * b) = qN a * qN b)
    (hqN_surj : Function.Surjective qN)
    (hqN_ker : ∀ x : Q, qN x = 1 ↔ x ∈ Nucleus Q)
    (heq : assocProb Q = 43 / 64) :
    ∃ φ : Q_N ≃ (Fin 3 → ZMod 2), ∀ a b : Q_N, φ (a * b) = φ a + φ b := by
  have hidx8 : 8 * cardSet (Nucleus Q) = Fintype.card Q :=
    (ahmadidelir_conjecture_bound H).2 heq
  rcases quotient_by_nucleus_exponent_two_abelian qN hqN_mul hqN_surj hqN_ker hidx8 with
    ⟨hcard, hexp2, hcomm, hassoc⟩
  exact equiv_C2_3_of_order_eight_exp_two hcard hexp2 hcomm hassoc

/-- **Theorem 1 (Converse — 100% Unconditional)**:
If `Q` is any finite Moufang loop admitting a surjective homomorphism `π : Q → (Fin 3 → ZMod 2)`
with kernel `Nucleus Q`, then `assocProb Q = 43 / 64` and `Assoc x y z ↔ det3 (π x) (π y) (π z) = 0`. -/
theorem ahmadidelir_conjecture_converse {Q : Type*} [MoufangLoop Q] [Fintype Q]
    (π : Q → (Fin 3 → ZMod 2))
    (hmul : ∀ a b, π (a * b) = π a + π b)
    (hsurj : Function.Surjective π)
    (hker : ∀ x : Q, π x = 0 ↔ x ∈ Nucleus Q) :
    assocProb Q = 43 / 64 ∧
      (∀ x y z : Q, Assoc x y z ↔ det3 (π x) (π y) (π z) = 0) :=
  ⟨assocProb_eq_of_quotient_C2_3 π hmul hsurj hker, assoc_iff_det3_eq_zero π hmul hker⟩

/-- **Theorem 1 (Sharpness — 100% Unconditional)**:
There exists a finite nonassociative Moufang loop of order 16 (namely `M(D_8, 2) = ExtremalLoop16`)
with associativity probability equal to `43 / 64`. -/
theorem ahmadidelir_sharpness :
    ∃ (Q : Type) (_ : MoufangLoop Q) (_ : Fintype Q),
      Fintype.card Q = 16 ∧ ¬ IsAssociative Q ∧ assocProb Q = 43 / 64 :=
  ⟨ExtremalLoop16, inferInstance, inferInstance,
    extremalLoop16_sharpness.1, extremalLoop16_sharpness.2.1, extremalLoop16_sharpness.2.2.1⟩

/-!
## Deriving `MinimalQuotientStructure` from the Published Grishkov–Zavarnitsine (`[GZ]`) Statements Alone

All external literature input is isolated in `GZPublishedInputs.{u}`, which records strictly the
three published Grishkov–Zavarnitsine (`arXiv:0709.2696`) results used in the paper:
1. `[GZ, §3 & Lemma 2]` (`enveloping_triality`): every finite minimal nonassociative Moufang loop
   is isomorphic to the triality loop `T.M` of its reduced enveloping group with triality `(D, T)`.
2. `[GZ, Lemma 4]` (`s_simple_orbit_classification`): classification of `S`-orbits on the simple
   direct factors of a nonabelian minimal normal `S`-subgroup `V ≃* (Fin n → F)` of a group with
   triality `(D, T)`.
3. `[GZ, Theorem 3(i)–(ii)]` (`paige_monolith_classification`): a finite minimal nonassociative
   Moufang loop with nonassociative monolith (equivalently, trivial group-type radical) is
   isomorphic to `PaigeSimple F` (`M(q)`) or `PaigeExt F` (`M(q).2`, with `q` odd) for a finite
   field `F`.

Every other reduction in Sections 1.2, 2, 4, and 5 of the paper is completely formalised inside
this repository (`Quotients.lean`, `Paige.lean`, `Triality.lean`, `TrialityChein.lean`).
-/

universe u

/-- **Published Grishkov–Zavarnitsine (`[GZ]`, arXiv:0709.2696) inputs** — the sole external
hypotheses for the entire formalization (zero global `axiom`s). -/
structure GZPublishedInputs : Prop where
  /-- `[GZ, §3 & Lemma 2]`: Every finite minimal nonassociative Moufang loop `R` is isomorphic to
  the triality loop `(T.M, T.mulM)` of its reduced enveloping group with triality `(D, T)`. -/
  enveloping_triality :
    ∀ (R : Type u) [MoufangLoop R] [Fintype R], IsMinimalNonassoc R →
      ∃ (D : Type u) (_ : Group D) (T : TrialityData D) (e : R ≃ T.M),
        ∀ a b : R, e (a * b) = T.mulM (e a) (e b)
  /-- `[GZ, Lemma 4]`: Classification of `S = ⟨σ, ρ⟩`-orbits on the simple direct factors of a
  nonabelian minimal normal `S`-subgroup `V ≃* (Fin n → F)` of a group with triality `(D, T)`. -/
  s_simple_orbit_classification :
    ∀ (D : Type u) [Group D] (T : TrialityData D)
      (V : Subgroup D) (hVσ : ∀ v ∈ V, T.σ v ∈ V) (hVρ : ∀ v ∈ V, T.ρ v ∈ V)
      (F : Type u) [Group F] [Fintype F] [IsSimpleGroup F]
      (hF : ¬ ∀ a b : F, a * b = b * a)
      (n : ℕ) [NeZero n] (eV : V ≃* (Fin n → F))
      (π_σ π_ρ : Equiv.Perm (Fin n)),
      (∀ (v : V) (i : Fin n), ∃ φ : MulAut F, eV ⟨T.σ v.1, hVσ v.1 v.2⟩ i = φ (eV v (π_σ⁻¹ i))) →
      (∀ (v : V) (i : Fin n), ∃ φ : MulAut F, eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ i = φ (eV v (π_ρ⁻¹ i))) →
      GZLemma4 T V hVσ hVρ eV π_σ π_ρ
  /-- `[GZ, Theorem 3(i)–(ii)]`: Every finite minimal nonassociative Moufang loop `R` with
  nonassociative monolith `A` is isomorphic to a finite Paige simple loop `M(q)` (`PaigeSimple F`)
  or its degree-2 extension `M(q).2` (`PaigeExt F`, with `q` odd). -/
  paige_monolith_classification :
    ∀ (R : Type u) [MoufangLoop R] [Fintype R],
      IsMinimalNonassoc R →
      ∀ (A : NormalSubloop R), A ≠ ⊥ →
        (∀ K : NormalSubloop R, K ≠ ⊥ → A.carrier ⊆ K.carrier) →
        (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ¬ Assoc a b c) →
        ∃ (F : Type u) (_ : Field F) (_ : Fintype F),
          Nonempty (LoopEquiv R (PaigeSimple F)) ∨
            (Odd (Fintype.card F) ∧ Nonempty (LoopEquiv R (PaigeExt F)))

/-- **Derivation of `MinimalQuotientStructure Q` from `GZPublishedInputs` alone**:
Combines:
- Section 1.2 (`exists_minimal_nonassoc_quotient`, `exists_monolith`),
- Section 2 (`nuclear_monolith_to_NuclearExtension`, 100% unconditional),
- Section 4 (`abelian_monolith_to_AffineExtension` from `[GZ, §3 & Lemma 2]` + `[GZ, Lemma 4]`),
- Section 5.1 (`paigeSimple_strict_half_bound`, `paigeExt_strict_half_bound` from `[GZ, Theorem 3(i)–(ii)]`),
- Section 5.2 (`nonabelian_group_monolith_to_Chein` from `[GZ, §3 & Lemma 2]` + `[GZ, Lemma 4]`). -/
theorem minimalQuotientStructure_of_GZ {Q : Type u} [MoufangLoop Q] [Fintype Q]
    (hGZ : GZPublishedInputs.{u}) (hnonassoc : ¬ IsAssociative Q) :
    Nonempty (MinimalQuotientStructure Q) := by
  classical
  obtain ⟨Qbar, instLoop, instFin, π, hπ_mul, hπ_surj, hmin⟩ :=
    exists_minimal_nonassoc_quotient (Fintype.card Q) Q rfl hnonassoc
  letI : MoufangLoop Qbar := instLoop
  letI : Fintype Qbar := instFin
  by_cases hN : Nucleus Qbar = {1}
  · obtain ⟨A, hAne, _, hAmono⟩ := exists_monolith hmin
    by_cases hA_assoc : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Assoc a b c
    · obtain ⟨D, instGrpD, T, eQ, heQ_mul⟩ := hGZ.enveloping_triality Qbar hmin
      letI : Group D := instGrpD
      by_cases hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
      · obtain ⟨G, instGrpG, instFinG, p, hp, U, instACG, instMod, instFinU, E, hnotnuc⟩ :=
          abelian_monolith_to_AffineExtension hmin hN A hAne hAmono hA_assoc hA_comm T eQ heQ_mul
            (fun V hVσ hVρ F _ _ _ hF n _ eV π_σ π_ρ hσ hρ =>
              hGZ.s_simple_orbit_classification D T V hVσ hVρ F hF n eV π_σ π_ρ hσ hρ)
        letI : Group G := instGrpG
        letI : Fintype G := instFinG
        letI : Fact p.Prime := hp
        letI : AddCommGroup U := instACG
        letI : Module (ZMod p) U := instMod
        letI : Fintype U := instFinU
        exact ⟨⟨Qbar, instLoop, instFin, hmin.1, π, hπ_mul, hπ_surj,
          MinimalQuotientCase.affine G p U E hnotnuc hN⟩⟩
      · obtain ⟨P, instGrpP, instFinP, iso, hP_nonab, hiso_mul⟩ :=
          nonabelian_group_monolith_to_Chein hmin A hAne hAmono hA_assoc hA_comm T eQ heQ_mul
            (fun V hVσ hVρ F _ _ _ hF n _ eV π_σ π_ρ hσ hρ =>
              hGZ.s_simple_orbit_classification D T V hVσ hVρ F hF n eV π_σ π_ρ hσ hρ)
        letI : Group P := instGrpP
        letI : Fintype P := instFinP
        exact ⟨⟨Qbar, instLoop, instFin, hmin.1, π, hπ_mul, hπ_surj,
          MinimalQuotientCase.chein P hP_nonab ⟨iso, hiso_mul⟩ hN⟩⟩
    · have hA_nonassoc : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ¬ Assoc a b c := by
        simpa [not_forall] using hA_assoc
      obtain ⟨F, instFieldF, instFinF, hPaige⟩ :=
        hGZ.paige_monolith_classification Qbar hmin A hAne hAmono hA_nonassoc
      letI : Field F := instFieldF
      letI : Fintype F := instFinF
      rcases hPaige with hPaige1 | ⟨_, hPaige2⟩
      · rcases hPaige1 with ⟨e⟩
        exact ⟨⟨Qbar, instLoop, instFin, hmin.1, π, hπ_mul, hπ_surj,
          MinimalQuotientCase.paige (e.strict_half_bound (paigeSimple_strict_half_bound F))⟩⟩
      · rcases hPaige2 with ⟨e⟩
        exact ⟨⟨Qbar, instLoop, instFin, hmin.1, π, hπ_mul, hπ_surj,
          MinimalQuotientCase.paige (e.strict_half_bound (paigeExt_strict_half_bound F))⟩⟩
  · obtain ⟨G, instGrpG, instFinG, p, hp, A, instACG, instMod, ⟨E⟩⟩ :=
      nuclear_monolith_to_NuclearExtension hmin hN
    letI : Group G := instGrpG
    letI : Fintype G := instFinG
    letI : Fact p.Prime := hp
    letI : AddCommGroup A := instACG
    letI : Module (ZMod p) A := instMod
    exact ⟨⟨Qbar, instLoop, instFin, hmin.1, π, hπ_mul, hπ_surj,
      MinimalQuotientCase.nuclear G p A E⟩⟩

/-- Noncomputable witness extracting a `MinimalQuotientStructure Q` from `GZPublishedInputs`. -/
noncomputable def mkMinimalQuotientStructure_of_GZ {Q : Type u} [MoufangLoop Q] [Fintype Q]
    (hGZ : GZPublishedInputs.{u}) (hnonassoc : ¬ IsAssociative Q) :
    MinimalQuotientStructure Q :=
  Classical.choice (minimalQuotientStructure_of_GZ hGZ hnonassoc)

/-- **Theorem 1 (Main Bound & Equality Index from `[GZ]` alone)**:
For any finite nonassociative Moufang loop `Q`, assuming strictly the published Grishkov–Zavarnitsine
results `GZPublishedInputs`:
1. `assocProb Q ≤ 43 / 64`.
2. If `assocProb Q = 43 / 64`, then `8 * cardSet (Nucleus Q) = Fintype.card Q`. -/
theorem ahmadidelir_conjecture_bound_of_GZ {Q : Type u} [MoufangLoop Q] [Fintype Q]
    (hGZ : GZPublishedInputs.{u}) (hnonassoc : ¬ IsAssociative Q) :
    assocProb Q ≤ 43 / 64 ∧
      (assocProb Q = 43 / 64 → 8 * cardSet (Nucleus Q) = Fintype.card Q) :=
  ahmadidelir_conjecture_bound (mkMinimalQuotientStructure_of_GZ hGZ hnonassoc)

/-- **Theorem 1 (Equality Characterization `Q / N(Q) ≅ C_2^3` from `[GZ]` alone)**:
For any finite nonassociative Moufang loop `Q`, assuming strictly `GZPublishedInputs`, if
`assocProb Q = 43 / 64` then any quotient `Q_N` of `Q` by `Nucleus Q` is isomorphic to
`C_2^3 = (Fin 3 → ZMod 2)`. -/
theorem ahmadidelir_conjecture_equality_of_GZ {Q Q_N : Type u} [MoufangLoop Q] [Fintype Q]
    [MoufangLoop Q_N] [Fintype Q_N]
    (hGZ : GZPublishedInputs.{u}) (hnonassoc : ¬ IsAssociative Q)
    (qN : Q → Q_N)
    (hqN_mul : ∀ a b, qN (a * b) = qN a * qN b)
    (hqN_surj : Function.Surjective qN)
    (hqN_ker : ∀ x : Q, qN x = 1 ↔ x ∈ Nucleus Q)
    (heq : assocProb Q = 43 / 64) :
    ∃ φ : Q_N ≃ (Fin 3 → ZMod 2), ∀ a b : Q_N, φ (a * b) = φ a + φ b :=
  ahmadidelir_conjecture_equality (mkMinimalQuotientStructure_of_GZ hGZ hnonassoc)
    qN hqN_mul hqN_surj hqN_ker heq

end MoufangAssoc
