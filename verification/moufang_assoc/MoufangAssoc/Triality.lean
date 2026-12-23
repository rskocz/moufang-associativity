import MoufangAssoc.Defs
import MoufangAssoc.Quotients
import MoufangAssoc.AffineTransport
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple

open scoped commutatorElement

/-!
# Section 4: Enveloping Groups with Triality, Characteristic Simplicity, and the Affine Reduction

This module formalizes Section 4 of `Moufang-Associativity.tex`:
1. `TrialityData D`: the exact published Grishkov–Zavarnitsine `[GZ, Section 3 & Lemma 2]`
   axioms for a reduced enveloping group with triality `D = 𝔈(Q)`.
2. Unconditional Section 4.1 proofs:
   - `finite_of_finite_M`: finiteness of `D` from finiteness of `M` via the action `t ↦ d t σ(d)⁻¹`
     and `Z_S(D) = 1`.
   - `M_inter_normal_S_eq`: `M ∩ U = ℳ(U)` for any normal `S`-subgroup `U ◁ D`, and
     `U ≠ ⊥ → M ∩ U ≠ {1}`.
   - `exists_minimal_normal_S_subgroup`: minimal nontrivial normal `S`-subgroup `V ◁ D`, proof that
     `V` is characteristically simple.
   - **Characteristic Simplicity Structure Theorem (100% proved in Lean)**:
     - Finite abelian characteristically simple ⇒ elementary abelian of prime exponent `p`.
     - Finite nonabelian characteristically simple ⇒ direct product `V ≃* (I → F)` of isomorphic
       finite nonabelian simple groups `F`, with every `α : MulAut V` acting by a coordinate
       permutation `π : Equiv.Perm I` and coordinatewise automorphisms `φ : I → MulAut F`.
3. `GZLemma4Orbit` / `GZLemma4`: the exact published `[GZ, Lemma 4]` classification of `S`-orbits
   on the simple factors of `V` (fixed singleton, permuted triple `F × F × F` with `σ = (12),
   ρ = (123)`, or graph-triality Paige singleton whose associated loop is simple & nonassociative).
4. Unconditional Section 4.2 proof (`abelian_monolith_to_AffineExtension`): if `Q` is minimal
   nonassociative with abelian monolith `A` and `N(Q) = {1}`, then `V` is elementary abelian and
   `Q` admits an explicit `AffineExtension Q G p U` with `U ⊈ N(Q)`.
-/

namespace MoufangAssoc

/-! ### Part 1: Published `[GZ, Section 3 & Lemma 2]` Triality Data and Section 4.1 -/

/-- Exact published `[GZ, Section 3 & Lemma 2]` structure of a reduced enveloping group with
triality `(D, σ, ρ)`. -/
structure TrialityData (D : Type u) [Group D] where
  σ : MulAut D
  ρ : MulAut D
  σ_sq : σ * σ = 1
  ρ_cube : ρ * ρ * ρ = 1
  σρ_sq : (σ * ρ) * (σ * ρ) = 1
  /-- Triality identity: `m · ρ(m) · ρ²(m) = 1` for all `m = d⁻¹ σ(d)`. -/
  triality : ∀ d : D, (d⁻¹ * σ d) * ρ (d⁻¹ * σ d) * ρ (ρ (d⁻¹ * σ d)) = 1
  /-- `[GZ, Lemma 2]`: `m` and `ρ(m)` commute for all `m = d⁻¹ σ(d)`. -/
  comm_rho : ∀ d : D, (d⁻¹ * σ d) * ρ (d⁻¹ * σ d) = ρ (d⁻¹ * σ d) * (d⁻¹ * σ d)
  /-- Reducedness `Z_S(D) = 1`: no nontrivial normal `S`-subgroup is fixed pointwise by `S`. -/
  reduced : ∀ U : Subgroup D, U.Normal →
    (∀ u ∈ U, σ u ∈ U) → (∀ u ∈ U, ρ u ∈ U) →
    (∀ u ∈ U, σ u = u ∧ ρ u = u) → U = ⊥
  /-- `[GZ, Lemma 2]`: `D = ⟨M, ρ(M)⟩`. -/
  gen_D : Subgroup.closure ({m : D | ∃ d : D, m = d⁻¹ * σ d} ∪
    {m : D | ∃ d : D, m = ρ (d⁻¹ * σ d)}) = ⊤

namespace TrialityData

variable {D : Type u} [Group D] (T : TrialityData D)

/-- The subset `M = {d⁻¹ * σ d | d ∈ D}` modeling the Moufang loop `Q`. -/
def Mset : Set D := {m : D | ∃ d : D, m = d⁻¹ * T.σ d}

/-- Type of elements in `M`. -/
abbrev M := {m : D // m ∈ T.Mset}

theorem σ_apply_σ (x : D) : T.σ (T.σ x) = x :=
  congrArg (fun f : MulAut D => f x) T.σ_sq

theorem ρ_apply_ρ_ρ (x : D) : T.ρ (T.ρ (T.ρ x)) = x :=
  congrArg (fun f : MulAut D => f x) T.ρ_cube

theorem ρ_symm_eq (x : D) : T.ρ.symm x = T.ρ (T.ρ x) := by
  apply T.ρ.injective
  rw [T.ρ.apply_symm_apply, T.ρ_apply_ρ_ρ]

theorem σ_ρ_eq (x : D) : T.σ (T.ρ x) = T.ρ (T.ρ (T.σ x)) := by
  have hmul : T.σ * T.ρ = T.ρ * T.ρ * T.σ := by
    have hinv : (T.σ * T.ρ)⁻¹ = T.σ * T.ρ := inv_eq_of_mul_eq_one_right T.σρ_sq
    rw [_root_.mul_inv_rev] at hinv
    have hσinv : T.σ⁻¹ = T.σ := inv_eq_of_mul_eq_one_right T.σ_sq
    have hρinv : T.ρ⁻¹ = T.ρ * T.ρ :=
      inv_eq_of_mul_eq_one_right (by simpa [_root_.mul_assoc] using T.ρ_cube)
    rw [hσinv, hρinv] at hinv
    exact hinv.symm
  exact congrArg (fun f : MulAut D => f x) hmul

theorem σ_ρ_ρ_eq (x : D) : T.σ (T.ρ (T.ρ x)) = T.ρ (T.σ x) := by
  have h := T.σ_ρ_eq (T.ρ x)
  nth_rw 2 [T.σ_ρ_eq] at h
  rw [T.ρ_apply_ρ_ρ] at h
  exact h

theorem one_mem_M : (1 : D) ∈ T.Mset := ⟨1, by simp⟩

theorem σ_mem_M {m : D} (hm : m ∈ T.Mset) : T.σ m = m⁻¹ := by
  rcases hm with ⟨d, rfl⟩
  rw [map_mul, map_inv, T.σ_apply_σ, _root_.mul_inv_rev, _root_.inv_inv]

theorem inv_mem_M {m : D} (hm : m ∈ T.Mset) : m⁻¹ ∈ T.Mset := by
  rcases hm with ⟨d, rfl⟩
  refine ⟨T.σ d, ?_⟩
  rw [_root_.mul_inv_rev, _root_.inv_inv, T.σ_apply_σ]

theorem triality_M {m : D} (hm : m ∈ T.Mset) : m * T.ρ m * T.ρ (T.ρ m) = 1 := by
  rcases hm with ⟨d, rfl⟩; exact T.triality d

theorem comm_rho_M {m : D} (hm : m ∈ T.Mset) : m * T.ρ m = T.ρ m * m := by
  rcases hm with ⟨d, rfl⟩; exact T.comm_rho d

theorem comm_rho_rho2_M {m : D} (hm : m ∈ T.Mset) : T.ρ m * T.ρ (T.ρ m) = T.ρ (T.ρ m) * T.ρ m := by
  have h := congrArg T.ρ (T.comm_rho_M hm)
  simpa [map_mul] using h

theorem comm_rho2_M {m : D} (hm : m ∈ T.Mset) : m * T.ρ (T.ρ m) = T.ρ (T.ρ m) * m := by
  have h := congrArg T.ρ (T.comm_rho_rho2_M hm)
  simpa [map_mul, T.ρ_apply_ρ_ρ] using h.symm

/-- Key Section 4.1 identity (line 360): `ρ(m)⁻¹ * σ(ρ(m)) = m` for every `m ∈ M`. -/
theorem rho_inv_mul_σ_rho {m : D} (hm : m ∈ T.Mset) : (T.ρ m)⁻¹ * T.σ (T.ρ m) = m := by
  rw [T.σ_ρ_eq, T.σ_mem_M hm, map_inv, map_inv]
  have htri := T.triality_M hm
  have hprod : T.ρ m * T.ρ (T.ρ m) = m⁻¹ := by
    have := congrArg (m⁻¹ * ·) htri
    simpa [_root_.mul_assoc] using this
  have hinv : (T.ρ (T.ρ m))⁻¹ * (T.ρ m)⁻¹ = m := by
    have := congrArg Inv.inv hprod
    simpa [_root_.mul_inv_rev, _root_.inv_inv] using this
  have hcomm : (T.ρ m)⁻¹ * (T.ρ (T.ρ m))⁻¹ = (T.ρ (T.ρ m))⁻¹ * (T.ρ m)⁻¹ := by
    rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, T.comm_rho_rho2_M hm]
  rw [hcomm, hinv]

/-- Triality multiplication `m ⋆ n = ρ(m)⁻¹ * n * ρ²(m)⁻¹` preserves `M`. -/
theorem triMul_mem_M {m n : D} (hm : m ∈ T.Mset) (hn : n ∈ T.Mset) :
    (T.ρ m)⁻¹ * n * (T.ρ (T.ρ m))⁻¹ ∈ T.Mset := by
  rcases hn with ⟨d, rfl⟩
  refine ⟨d * T.ρ m, ?_⟩
  rw [_root_.mul_inv_rev, map_mul, T.σ_ρ_eq, T.σ_mem_M hm, map_inv, map_inv]
  group

/-- The triality product on `T.M`. -/
def mulM (x y : T.M) : T.M :=
  ⟨(T.ρ x.1)⁻¹ * y.1 * (T.ρ (T.ρ x.1))⁻¹, T.triMul_mem_M x.2 y.2⟩

/-- The group action `d • t = d * t * σ(d)⁻¹` of `D` on `M`. -/
def actOnM (d : D) : Equiv.Perm T.M where
  toFun t := ⟨d * t.1 * (T.σ d)⁻¹, by
    rcases t.2 with ⟨x, hx⟩
    refine ⟨x * d⁻¹, ?_⟩
    rw [hx, _root_.mul_inv_rev, _root_.inv_inv, map_mul, map_inv]; group⟩
  invFun t := ⟨d⁻¹ * t.1 * T.σ d, by
    rcases t.2 with ⟨x, hx⟩
    refine ⟨x * d, ?_⟩
    rw [hx, _root_.mul_inv_rev, map_mul]; group⟩
  left_inv t := by apply Subtype.ext; group
  right_inv t := by apply Subtype.ext; group

/-- **Section 4.1 Finiteness of `D` (line 357)**:
If `M` is finite, then `D` is finite. -/
theorem finite_of_finite_M [Finite T.M] : Finite D := by
  let α : D →* Equiv.Perm T.M :=
    { toFun := T.actOnM
      map_one' := by ext t; simp [actOnM]
      map_mul' := fun d₁ d₂ => by
        ext t
        change d₁ * d₂ * t.1 * (T.σ (d₁ * d₂))⁻¹ =
          d₁ * (d₂ * t.1 * (T.σ d₂)⁻¹) * (T.σ d₁)⁻¹
        rw [map_mul, _root_.mul_inv_rev]; group }
  let K : Subgroup D := α.ker
  have hK_norm : K.Normal := α.normal_ker
  have hK_fix_σ : ∀ d ∈ K, T.σ d = d := by
    intro d hd
    have h1 : α d ⟨1, T.one_mem_M⟩ = ⟨1, T.one_mem_M⟩ := by rw [hd]; rfl
    have hval : d * 1 * (T.σ d)⁻¹ = 1 := congrArg Subtype.val h1
    rw [_root_.mul_one] at hval
    exact (mul_inv_eq_one.mp hval).symm
  let φ : D → Equiv.Perm T.M × Equiv.Perm T.M × Equiv.Perm T.M :=
    fun d => (α d, α (T.ρ d), α (T.ρ (T.ρ d)))
  have hφ_inj : Function.Injective φ := by
    let KS : Subgroup D := K ⊓ K.comap T.ρ.toMonoidHom ⊓ K.comap (T.ρ * T.ρ).toMonoidHom
    have hKS_norm : KS.Normal := by
      letI : K.Normal := hK_norm
      letI : (K.comap T.ρ.toMonoidHom).Normal := Subgroup.Normal.comap hK_norm T.ρ.toMonoidHom
      letI : (K.comap (T.ρ * T.ρ).toMonoidHom).Normal :=
        Subgroup.Normal.comap hK_norm (T.ρ * T.ρ).toMonoidHom
      infer_instance
    have hKS_fix : ∀ u ∈ KS, T.σ u = u ∧ T.ρ u = u := by
      intro u ⟨⟨hu0, hu1⟩, _⟩
      have hσ0 : T.σ u = u := hK_fix_σ u hu0
      have hσ1 : T.σ (T.ρ u) = T.ρ u := hK_fix_σ (T.ρ u) hu1
      rw [T.σ_ρ_eq, hσ0] at hσ1
      have hρu : T.ρ u = u := by
        have := congrArg T.ρ hσ1
        rw [T.ρ_apply_ρ_ρ] at this
        exact hσ1.symm.trans this.symm
      exact ⟨hσ0, hρu⟩
    have hKS_σ : ∀ u ∈ KS, T.σ u ∈ KS := fun u hu => by rw [(hKS_fix u hu).1]; exact hu
    have hKS_ρ : ∀ u ∈ KS, T.ρ u ∈ KS := fun u hu => by rw [(hKS_fix u hu).2]; exact hu
    have hKS_bot : KS = ⊥ := T.reduced KS hKS_norm hKS_σ hKS_ρ hKS_fix
    intro d₁ d₂ hEq
    have hEq0 : α d₁ = α d₂ := congrArg Prod.fst hEq
    have hEq1 : α (T.ρ d₁) = α (T.ρ d₂) := congrArg (fun p => p.2.1) hEq
    have hEq2 : α (T.ρ (T.ρ d₁)) = α (T.ρ (T.ρ d₂)) := congrArg (fun p => p.2.2) hEq
    have h0 : α (d₁ * d₂⁻¹) = 1 := by
      rw [map_mul, map_inv, hEq0, mul_inv_cancel]
    have h1 : α (T.ρ (d₁ * d₂⁻¹)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, hEq1, mul_inv_cancel]
    have h2 : α (T.ρ (T.ρ (d₁ * d₂⁻¹))) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, map_mul, map_inv, hEq2, mul_inv_cancel]
    have hmem : d₁ * d₂⁻¹ ∈ KS := ⟨⟨h0, h1⟩, h2⟩
    rw [hKS_bot, Subgroup.mem_bot] at hmem
    exact mul_inv_eq_one.mp hmem
  exact Finite.of_injective φ hφ_inj

/-- **Section 4.1 (`M ∩ U = ℳ(U)`, lines 359–360)**:
For any normal `S`-subgroup `U ◁ D`, `M ∩ U = {u⁻¹ * σ u | u ∈ U}`. -/
theorem M_inter_normal_S_eq (U : Subgroup D)
    (hσ : ∀ u ∈ U, T.σ u ∈ U) (hρ : ∀ u ∈ U, T.ρ u ∈ U) :
    {m : D | m ∈ T.Mset ∧ m ∈ U} = {m : D | ∃ u ∈ U, m = u⁻¹ * T.σ u} := by
  ext m
  constructor
  · rintro ⟨hmM, hmU⟩
    exact ⟨T.ρ m, hρ m hmU, (T.rho_inv_mul_σ_rho hmM).symm⟩
  · rintro ⟨u, huU, rfl⟩
    exact ⟨⟨u, rfl⟩, U.mul_mem (U.inv_mem huU) (hσ u huU)⟩

/-- **Section 4.1 (line 360)**: If `U ◁ D` is a nontrivial normal `S`-subgroup, then `M ∩ U` is
nontrivial. -/
theorem exists_ne_one_M_inter (U : Subgroup D) (hUnorm : U.Normal)
    (hσ : ∀ u ∈ U, T.σ u ∈ U) (hρ : ∀ u ∈ U, T.ρ u ∈ U) (hUne : U ≠ ⊥) :
    ∃ m : D, m ∈ T.Mset ∧ m ∈ U ∧ m ≠ 1 := by
  by_contra hall
  push Not at hall
  have hfix_σ : ∀ u ∈ U, T.σ u = u := by
    intro u hu
    have h1 := hall (u⁻¹ * T.σ u) ⟨u, rfl⟩ (U.mul_mem (U.inv_mem hu) (hσ u hu))
    exact (inv_mul_eq_one.mp h1).symm
  have hfix_ρ : ∀ u ∈ U, T.ρ u = u := by
    intro u hu
    have h1 := hfix_σ (T.ρ u) (hρ u hu)
    rw [T.σ_ρ_eq, hfix_σ u hu] at h1
    have h2 := congrArg T.ρ h1
    rw [T.ρ_apply_ρ_ρ] at h2
    exact h1.symm.trans h2.symm
  exact hUne (T.reduced U hUnorm hσ hρ (fun u hu => ⟨hfix_σ u hu, hfix_ρ u hu⟩))

/-- **Section 4.1 (line 360)**: For a finite group with triality `D ≠ ⊥`, there exists a minimal
nontrivial normal `S`-subgroup `V ◁ D`, and `V` is characteristically simple. -/
theorem exists_minimal_normal_S_subgroup [Fintype D] (hDne : ∃ d : D, d ≠ 1) :
    ∃ V : Subgroup D,
      V.Normal ∧ V ≠ ⊥ ∧
      (∀ v ∈ V, T.σ v ∈ V) ∧ (∀ v ∈ V, T.ρ v ∈ V) ∧
      (∀ U : Subgroup D, U.Normal → (∀ u ∈ U, T.σ u ∈ U) → (∀ u ∈ U, T.ρ u ∈ U) →
        U ≤ V → U = ⊥ ∨ U = V) ∧
      (∀ K : Subgroup V, K.Characteristic → K = ⊥ ∨ K = ⊤) := by
  classical
  let S : Set ℕ :=
    {n | ∃ V : Subgroup D, V.Normal ∧ V ≠ ⊥ ∧
      (∀ v ∈ V, T.σ v ∈ V) ∧ (∀ v ∈ V, T.ρ v ∈ V) ∧ cardSet (V : Set D) = n}
  have hSne : S.Nonempty := by
    refine ⟨cardSet ((⊤ : Subgroup D) : Set D), ⊤, inferInstance, ?_, fun _ _ => trivial,
      fun _ _ => trivial, rfl⟩
    intro htop
    rcases hDne with ⟨d, hd⟩
    have : d ∈ (⊥ : Subgroup D) := htop ▸ (Subgroup.mem_top d)
    exact hd this
  rcases Nat.find_spec hSne with ⟨V, hVnorm, hVne, hVσ, hVρ, hVcard⟩
  have hVmin : ∀ U : Subgroup D, U.Normal → (∀ u ∈ U, T.σ u ∈ U) → (∀ u ∈ U, T.ρ u ∈ U) →
      U ≤ V → U = ⊥ ∨ U = V := by
    intro U hUnorm hUσ hUρ hUle
    by_cases hUb : U = ⊥
    · exact Or.inl hUb
    · right
      have hge : cardSet (V : Set D) ≤ cardSet (U : Set D) := by
        rw [hVcard]; exact Nat.find_min' hSne ⟨U, hUnorm, hUb, hUσ, hUρ, rfl⟩
      have hsub : Finset.univ.filter (fun x : D => x ∈ (U : Set D)) ⊆
          Finset.univ.filter (fun x : D => x ∈ (V : Set D)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hUle hx
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [← cardSet_eq_card_filter, ← cardSet_eq_card_filter]; exact hge)
      ext x
      have := Finset.ext_iff.mp heq x
      simpa using this
  have hVchar : ∀ K : Subgroup V, K.Characteristic → K = ⊥ ∨ K = ⊤ := by
    intro K hKchar
    let U : Subgroup D := K.map V.subtype
    have hUle : U ≤ V := Subgroup.map_subtype_le K
    have hUnorm : U.Normal := by
      constructor
      intro u hu g
      rcases hu with ⟨v, hvK, rfl⟩
      let cg : MulAut V :=
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hVnorm.conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa using hVnorm.conj_mem x.1 x.2 g⁻¹⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x y => Subtype.ext (by
            change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
      have hmem : cg v ∈ K := by
        change v ∈ K.comap cg.toMonoidHom
        rw [hKchar.fixed cg]; exact hvK
      exact ⟨cg v, hmem, rfl⟩
    have hUσ : ∀ u ∈ U, T.σ u ∈ U := by
      rintro u ⟨v, hvK, rfl⟩
      let σV : MulAut V :=
        { toFun := fun x => ⟨T.σ x.1, hVσ x.1 x.2⟩
          invFun := fun x => ⟨T.σ x.1, hVσ x.1 x.2⟩
          left_inv := fun x => Subtype.ext (T.σ_apply_σ x.1)
          right_inv := fun x => Subtype.ext (T.σ_apply_σ x.1)
          map_mul' := fun x y => Subtype.ext (map_mul T.σ x.1 y.1) }
      have hmem : σV v ∈ K := by
        change v ∈ K.comap σV.toMonoidHom
        rw [hKchar.fixed σV]; exact hvK
      exact ⟨σV v, hmem, rfl⟩
    have hUρ : ∀ u ∈ U, T.ρ u ∈ U := by
      rintro u ⟨v, hvK, rfl⟩
      let ρV : MulAut V :=
        { toFun := fun x => ⟨T.ρ x.1, hVρ x.1 x.2⟩
          invFun := fun x => ⟨T.ρ (T.ρ x.1), hVρ _ (hVρ x.1 x.2)⟩
          left_inv := fun x => Subtype.ext (T.ρ_apply_ρ_ρ x.1)
          right_inv := fun x => Subtype.ext (T.ρ_apply_ρ_ρ x.1)
          map_mul' := fun x y => Subtype.ext (map_mul T.ρ x.1 y.1) }
      have hmem : ρV v ∈ K := by
        change v ∈ K.comap ρV.toMonoidHom
        rw [hKchar.fixed ρV]; exact hvK
      exact ⟨ρV v, hmem, rfl⟩
    rcases hVmin U hUnorm hUσ hUρ hUle with hUb | hUV
    · left
      rw [eq_bot_iff]
      intro v hvK
      have hvU : v.1 ∈ U := ⟨v, hvK, rfl⟩
      rw [hUb, Subgroup.mem_bot] at hvU
      exact Subtype.ext hvU
    · right
      rw [eq_top_iff]
      intro v _
      have hvU : v.1 ∈ U := hUV.symm ▸ v.2
      rcases hvU with ⟨w, hwK, hwv⟩
      have : w = v := Subtype.ext hwv
      rwa [← this]
  exact ⟨V, hVnorm, hVne, hVσ, hVρ, hVmin, hVchar⟩

/-- Given a bijection `e : Q ≃ T.M` matching loop multiplication with `T.mulM`, the subset
`{q : Q | (e q).1 ∈ U}` for any normal `S`-subgroup `U ◁ D` is a `NormalSubloop Q`. -/
def normalSubloopOfNormalS {Q : Type*} [MoufangLoop Q] (e : Q ≃ T.M)
    (he_mul : ∀ a b : Q, e (a * b) = T.mulM (e a) (e b))
    (U : Subgroup D) (hUnorm : U.Normal)
    (hσ : ∀ u ∈ U, T.σ u ∈ U) (hρ : ∀ u ∈ U, T.ρ u ∈ U) : NormalSubloop Q :=
  have he_one : e 1 = ⟨1, T.one_mem_M⟩ := by
    have h := he_mul 1 1
    rw [MoufangLoop.one_mul] at h
    have hval := congrArg Subtype.val h
    change (e 1).1 = (T.ρ (e 1).1)⁻¹ * (e 1).1 * (T.ρ (T.ρ (e 1).1))⁻¹ at hval
    have hcomm := T.comm_rho_M (e 1).2
    have hsq : (T.ρ (e 1).1)⁻¹ * (e 1).1 * (T.ρ (T.ρ (e 1).1))⁻¹ = (e 1).1 * (e 1).1 := by
      have h1 : (T.ρ (e 1).1)⁻¹ * (e 1).1 = (e 1).1 * (T.ρ (e 1).1)⁻¹ := by
        have := congrArg (fun t => (T.ρ (e 1).1)⁻¹ * t * (T.ρ (e 1).1)⁻¹) hcomm
        simpa [_root_.mul_assoc] using this
      have h2 : (T.ρ (e 1).1)⁻¹ * (T.ρ (T.ρ (e 1).1))⁻¹ = (e 1).1 := by
        have h' := T.rho_inv_mul_σ_rho (e 1).2
        rw [T.σ_ρ_eq, T.σ_mem_M (e 1).2, map_inv, map_inv] at h'
        exact h'
      calc (T.ρ (e 1).1)⁻¹ * (e 1).1 * (T.ρ (T.ρ (e 1).1))⁻¹
          = (e 1).1 * (T.ρ (e 1).1)⁻¹ * (T.ρ (T.ρ (e 1).1))⁻¹ := by rw [h1]
        _ = (e 1).1 * ((T.ρ (e 1).1)⁻¹ * (T.ρ (T.ρ (e 1).1))⁻¹) := _root_.mul_assoc _ _ _
        _ = (e 1).1 * (e 1).1 := by rw [h2]
    rw [hsq] at hval
    apply Subtype.ext
    exact _root_.mul_left_cancel (a := (e 1).1) (by rw [_root_.mul_one]; exact hval.symm)
  have he_inv : ∀ a : Q, (e a⁻¹).1 = ((e a).1)⁻¹ := by
    intro a
    have h := congrArg Subtype.val (he_mul a a⁻¹)
    rw [mul_inv_self, he_one] at h
    change (1 : D) = (T.ρ (e a).1)⁻¹ * (e a⁻¹).1 * (T.ρ (T.ρ (e a).1))⁻¹ at h
    have h2 : T.ρ (e a).1 * T.ρ (T.ρ (e a).1) = ((e a).1)⁻¹ := by
      have := congrArg (((e a).1)⁻¹ * ·) (T.triality_M (e a).2)
      simpa [_root_.mul_assoc] using this
    have h3 : (e a⁻¹).1 = T.ρ (e a).1 * T.ρ (T.ρ (e a).1) := by
      have := congrArg (fun t => T.ρ (e a).1 * t * T.ρ (T.ρ (e a).1)) h.symm
      simpa [_root_.mul_assoc] using this
    rw [h3, h2]
  -- Quotient map `q : D →* D ⧸ U`
  letI : U.Normal := hUnorm
  let q : D →* D ⧸ U := QuotientGroup.mk' U
  have hq_eq_iff : ∀ a b : Q, (e (a * b⁻¹)).1 ∈ U ↔ q (e a).1 = q (e b).1 := by
    intro a b
    have hmul : (e (a * b⁻¹)).1 = (T.ρ (e a).1)⁻¹ * ((e b).1)⁻¹ * (T.ρ (T.ρ (e a).1))⁻¹ := by
      have := congrArg Subtype.val (he_mul a b⁻¹)
      simpa [mulM, he_inv] using this
    rw [hmul, ← QuotientGroup.eq_one_iff]
    change q ((T.ρ (e a).1)⁻¹ * ((e b).1)⁻¹ * (T.ρ (T.ρ (e a).1))⁻¹) = 1 ↔ q (e a).1 = q (e b).1
    rw [map_mul, map_mul, map_inv, map_inv, map_inv]
    have hprod : (q (T.ρ (e a).1))⁻¹ * (q (T.ρ (T.ρ (e a).1)))⁻¹ = q (e a).1 := by
      rw [← map_inv q, ← map_inv q, ← map_mul q]
      have h' := T.rho_inv_mul_σ_rho (e a).2
      rw [T.σ_ρ_eq, T.σ_mem_M (e a).2, map_inv, map_inv] at h'
      rw [h']
    constructor
    · intro h1
      have h2 : (q (T.ρ (e a).1))⁻¹ * (q (e b).1)⁻¹ = q (T.ρ (T.ρ (e a).1)) :=
        mul_inv_eq_one.mp h1
      have h3 : (q (e b).1)⁻¹ = q (T.ρ (e a).1) * q (T.ρ (T.ρ (e a).1)) := by
        have := congrArg (q (T.ρ (e a).1) * ·) h2; simpa [_root_.mul_assoc] using this
      have h4 : q (e b).1 = (q (T.ρ (e a).1) * q (T.ρ (T.ρ (e a).1)))⁻¹ := by
        have := congrArg Inv.inv h3; simpa using this
      rw [h4, _root_.mul_inv_rev]
      have htri : q (e a).1 * q (T.ρ (e a).1) * q (T.ρ (T.ρ (e a).1)) = 1 := by
        rw [← map_mul, ← map_mul, T.triality_M (e a).2, map_one]
      have h5 : q (T.ρ (e a).1) * q (T.ρ (T.ρ (e a).1)) = (q (e a).1)⁻¹ := by
        have := congrArg ((q (e a).1)⁻¹ * ·) htri; simpa [_root_.mul_assoc] using this
      rw [← _root_.mul_inv_rev, h5, _root_.inv_inv]
    · intro hab
      rw [← hab]
      have hcomm : q (T.ρ (e a).1) * q (e a).1 = q (e a).1 * q (T.ρ (e a).1) := by
        rw [← map_mul, ← map_mul, T.comm_rho_M (e a).2]
      have hcomm' : (q (T.ρ (e a).1))⁻¹ * (q (e a).1)⁻¹ = (q (e a).1)⁻¹ * (q (T.ρ (e a).1))⁻¹ := by
        rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hcomm]
      rw [hcomm', _root_.mul_assoc, hprod, inv_mul_cancel]
  -- Induced ρbar on `D ⧸ U`
  have hq_ρ : ∀ x y : D, q x = q y → q (T.ρ x) = q (T.ρ y) := by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ U := (QuotientGroup.eq).mp hxy
    apply QuotientGroup.eq.mpr
    have : (T.ρ x)⁻¹ * T.ρ y = T.ρ (x⁻¹ * y) := by rw [map_mul, map_inv]
    rw [this]; exact hρ _ hmem
  { carrier := {a : Q | (e a).1 ∈ U}
    one_mem' := by show (e 1).1 ∈ U; rw [he_one]; exact U.one_mem
    inv_mem' := fun {a} ha => by show (e a⁻¹).1 ∈ U; rw [he_inv]; exact U.inv_mem ha
    trans' := fun {a b c} h1 h2 => by
      change (e (a * b⁻¹)).1 ∈ U at h1
      change (e (b * c⁻¹)).1 ∈ U at h2
      change (e (a * c⁻¹)).1 ∈ U
      rw [hq_eq_iff] at h1 h2 ⊢; exact h1.trans h2
    mul_congr' := fun {a b c d} h1 h2 => by
      change (e (a * b⁻¹)).1 ∈ U at h1
      change (e (c * d⁻¹)).1 ∈ U at h2
      change (e ((a * c) * (b * d)⁻¹)).1 ∈ U
      rw [hq_eq_iff] at h1 h2 ⊢
      have hmul1 := congrArg Subtype.val (he_mul a c)
      have hmul2 := congrArg Subtype.val (he_mul b d)
      change (e (a * c)).1 = (T.ρ (e a).1)⁻¹ * (e c).1 * (T.ρ (T.ρ (e a).1))⁻¹ at hmul1
      change (e (b * d)).1 = (T.ρ (e b).1)⁻¹ * (e d).1 * (T.ρ (T.ρ (e b).1))⁻¹ at hmul2
      rw [hmul1, hmul2, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv,
          hq_ρ _ _ h1, h2, hq_ρ _ _ (hq_ρ _ _ h1)] }

end TrialityData

/-! ### Part 2: Structure of Finite Characteristically Simple Groups (100% Proved in Lean) -/

section CharSimple

/-- A finite nontrivial abelian characteristically simple group is elementary abelian of prime
exponent `p`. -/
theorem charSimple_abelian_prime_exp {V : Type u} [Group V] [Fintype V]
    (hchar : ∀ K : Subgroup V, K.Characteristic → K = ⊥ ∨ K = ⊤)
    (hnt : ∃ v : V, v ≠ 1)
    (hab : ∀ x y : V, x * y = y * x) :
    ∃ (p : ℕ), p.Prime ∧ ∀ v : V, v ^ p = 1 := by
  have hcard : 1 < Fintype.card V := by
    rcases hnt with ⟨v, hv⟩
    exact Fintype.one_lt_card_iff.mpr ⟨v, 1, hv⟩
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcard)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v0, hv0⟩ := exists_prime_orderOf_dvd_card p hdvd
  let K : Subgroup V :=
    { carrier := {v : V | v ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb => by
        show (a * b) ^ p = 1
        rw [Commute.mul_pow (hab a b), ha, hb, _root_.mul_one]
      inv_mem' := fun {a} ha => by
        show a⁻¹ ^ p = 1
        rw [inv_pow, ha, _root_.inv_one] }
  have hKchar : K.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_le]
    intro f v hv
    have hv' : (f v) ^ p = 1 := hv
    rw [← map_pow] at hv'
    exact f.injective (hv'.trans (map_one f).symm)
  have hKne : K ≠ ⊥ := by
    intro hbot
    have hv0K : v0 ∈ K := by show v0 ^ p = 1; rw [← hv0]; exact pow_orderOf_eq_one v0
    rw [hbot, Subgroup.mem_bot] at hv0K
    rw [hv0K, orderOf_one] at hv0
    exact hp.ne_one hv0.symm
  have hKtop : K = ⊤ := (hchar K hKchar).resolve_left hKne
  refine ⟨p, hp, fun v => ?_⟩
  have : v ∈ K := hKtop.symm ▸ Subgroup.mem_top v
  exact this

/-- Helper: product of a list of pairwise commuting elements distributes over multiplication. -/
private theorem list_prod_mul_of_comm {G : Type*} [Group G] :
    ∀ (l₁ l₂ : List G), l₁.length = l₂.length →
      (∀ (i j : ℕ) (hi : i < l₁.length) (hj : j < l₂.length), i ≠ j →
        l₁[i] * l₂[j] = l₂[j] * l₁[i]) →
      (l₁.zipWith (· * ·) l₂).prod = l₁.prod * l₂.prod
  | [], [], _, _ => by simp
  | a :: t₁, b :: t₂, hlen, hcomm => by
      simp only [List.zipWith_cons_cons, List.prod_cons]
      have hlen' : t₁.length = t₂.length := Nat.succ.inj hlen
      have hih := list_prod_mul_of_comm t₁ t₂ hlen' (fun i j hi hj hne => by
        have := hcomm (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
        simpa using this)
      rw [hih]
      have hb_comm_t1 : t₁.prod * b = b * t₁.prod := by
        have hmem : ∀ x ∈ t₁, x * b = b * x := by
          intro x hx
          rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
          have := hcomm (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.zero_lt_succ _) (by omega)
          simpa using this
        clear hih hcomm hlen hlen'
        induction t₁ with
        | nil => simp
        | cons u us ih =>
          rw [List.prod_cons, _root_.mul_assoc, ih (fun x hx => hmem x (List.mem_cons_of_mem u hx)),
              ← _root_.mul_assoc, hmem u List.mem_cons_self, _root_.mul_assoc]
      calc a * b * (t₁.prod * t₂.prod) = a * (b * t₁.prod) * t₂.prod := by group
        _ = a * (t₁.prod * b) * t₂.prod := by rw [hb_comm_t1]
        _ = a * t₁.prod * (b * t₂.prod) := by group

/-- Helper: `(List.ofFn f).prod = f k` when `f i = 1` for all `i ≠ k`. -/
private theorem list_ofFn_prod_single {V : Type*} [Group V] :
    ∀ (m : ℕ) (f : Fin m → V) (k : Fin m),
      (∀ i : Fin m, i ≠ k → f i = 1) → (List.ofFn f).prod = f k
  | 0, _, k, _ => Fin.elim0 k
  | m + 1, f, k, hk => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases (motive := fun k => (∀ i : Fin (m + 1), i ≠ k → f i = 1) →
        f 0 * (List.ofFn (fun i : Fin m => f i.succ)).prod = f k) ?_ ?_ k hk
    · intro hk0
      have hrest : (List.ofFn (fun j : Fin m => f j.succ)).prod = 1 := by
        have h1 : ∀ (r : ℕ) (g : Fin r → V), (∀ j, g j = 1) → (List.ofFn g).prod = 1 := by
          intro r; induction r with
          | zero => intro _ _; simp
          | succ r ihr =>
            intro g hg; rw [List.ofFn_succ, List.prod_cons, hg 0, _root_.one_mul]
            exact ihr _ (fun j => hg j.succ)
        exact h1 m _ (fun j => hk0 j.succ (Fin.succ_ne_zero j))
      rw [hrest, _root_.mul_one]
    · intro j hkj
      rw [hkj 0 (Fin.succ_ne_zero j).symm, _root_.one_mul]
      exact list_ofFn_prod_single m (fun i => f i.succ) j
        (fun i hi => hkj i.succ (fun h => hi (Fin.succ_injective _ h)))

/-- Helper: every element of `Fin n → G` produces a product in `V` via pairwise commuting
homomorphisms `ι : Fin n → (G →* V)`. -/
private def prodOfFin {G V : Type*} [Group G] [Group V] {n : ℕ}
    (ι : Fin n → (G →* V))
    (hcomm : ∀ i j : Fin n, i ≠ j → ∀ a b : G, ι i a * ι j b = ι j b * ι i a) :
    (Fin n → G) →* V where
  toFun v := (List.ofFn (fun i : Fin n => ι i (v i))).prod
  map_one' := by
    have h1 : ∀ (r : ℕ) (g : Fin r → V), (∀ j, g j = 1) → (List.ofFn g).prod = 1 := by
      intro r; induction r with
      | zero => intro _ _; simp
      | succ r ihr =>
        intro g hg; rw [List.ofFn_succ, List.prod_cons, hg 0, _root_.one_mul]
        exact ihr _ (fun j => hg j.succ)
    exact h1 n (fun i => ι i 1) (fun i => map_one (ι i))
  map_mul' v₁ v₂ := by
    have hzip : List.ofFn (fun i : Fin n => ι i (v₁ i * v₂ i)) =
        (List.ofFn (fun i : Fin n => ι i (v₁ i))).zipWith (· * ·)
          (List.ofFn (fun i : Fin n => ι i (v₂ i))) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [map_mul]
    change (List.ofFn (fun i : Fin n => ι i (v₁ i * v₂ i))).prod = _
    rw [hzip]
    exact list_prod_mul_of_comm _ _ (by simp) (fun i j hi hj hne => by
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hcomm ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hne (congrArg Fin.val h)) _ _)

private theorem prodOfFin_single {G V : Type*} [Group G] [Group V] {n : ℕ}
    (ι : Fin n → (G →* V))
    (hcomm : ∀ i j : Fin n, i ≠ j → ∀ a b : G, ι i a * ι j b = ι j b * ι i a)
    (k : Fin n) (x : G) :
    prodOfFin ι hcomm (fun i => if i = k then x else 1) = ι k x := by
  classical
  change (List.ofFn (fun i : Fin n => ι i (if i = k then x else 1))).prod = ι k x
  have h := list_ofFn_prod_single n (fun i => ι i (if i = k then x else 1)) k
    (fun i hi => by simp [hi])
  simpa using h

/-- **Finite Nonabelian Characteristically Simple Structure Theorem (100% Proved in Lean)**:
If `V` is a finite nonabelian characteristically simple group, then there exist a finite nonabelian
simple group `F`, a positive `n`, and a group isomorphism `e : V ≃* (Fin n → F)` such that every
`α : MulAut V` permutes the coordinates `Fin n` and acts by `MulAut F` on each factor. -/
theorem charSimple_nonabelian_decomp {V : Type u} [Group V] [Fintype V]
    (hchar : ∀ K : Subgroup V, K.Characteristic → K = ⊥ ∨ K = ⊤)
    (hnonab : ¬ ∀ x y : V, x * y = y * x) :
    ∃ (F : Type u) (_ : Group F) (_ : Fintype F)
      (n : ℕ) (_ : NeZero n)
      (e : V ≃* (Fin n → F)),
      IsSimpleGroup F ∧
      (¬ ∀ a b : F, a * b = b * a) ∧
      (∀ α : MulAut V, ∃ (π : Equiv.Perm (Fin n)) (φ : Fin n → MulAut F),
        ∀ (v : Fin n → F) (i : Fin n), e (α (e.symm v)) i = φ i (v (π⁻¹ i))) := by
  classical
  -- Step 1: Pick a minimal nontrivial normal subgroup `F0 ◁ V`.
  let S : Set ℕ := {m | ∃ M : Subgroup V, M.Normal ∧ M ≠ ⊥ ∧ cardSet (M : Set V) = m}
  have hSne : S.Nonempty := by
    refine ⟨cardSet ((⊤ : Subgroup V) : Set V), ⊤, inferInstance, ?_, rfl⟩
    intro htop
    apply hnonab; intro x y
    have hx : x = 1 := by
      have h : x ∈ (⊥ : Subgroup V) := htop ▸ Subgroup.mem_top x
      exact h
    have hy : y = 1 := by
      have h : y ∈ (⊥ : Subgroup V) := htop ▸ Subgroup.mem_top y
      exact h
    simp [hx, hy]
  rcases Nat.find_spec hSne with ⟨F0, hF0norm, hF0ne, hF0card⟩
  have hF0min : ∀ M : Subgroup V, M.Normal → M ≤ F0 → M = ⊥ ∨ M = F0 := by
    intro M hMnorm hMle
    by_cases hMb : M = ⊥
    · exact Or.inl hMb
    · right
      have hge : cardSet (F0 : Set V) ≤ cardSet (M : Set V) := by
        rw [hF0card]; exact Nat.find_min' hSne ⟨M, hMnorm, hMb, rfl⟩
      have hsub : Finset.univ.filter (fun x : V => x ∈ (M : Set V)) ⊆
          Finset.univ.filter (fun x : V => x ∈ (F0 : Set V)) := fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hMle hx
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [← cardSet_eq_card_filter, ← cardSet_eq_card_filter]; exact hge)
      ext x; have := Finset.ext_iff.mp heq x; simpa using this
  have hImg_norm : ∀ f : MulAut V, (F0.map f.toMonoidHom).Normal := fun f =>
    Subgroup.Normal.map hF0norm f.toMonoidHom f.surjective
  have hImg_min : ∀ (f : MulAut V) (M : Subgroup V), M.Normal → M ≤ F0.map f.toMonoidHom →
      M = ⊥ ∨ M = F0.map f.toMonoidHom := by
    intro f M hMnorm hMle
    let M' := M.comap f.toMonoidHom
    have hM'norm : M'.Normal := Subgroup.Normal.comap hMnorm f.toMonoidHom
    have hM'le : M' ≤ F0 := by
      intro x hx
      rcases hMle hx with ⟨y, hyF0, hfy⟩
      have : y = x := f.injective hfy
      rwa [← this]
    rcases hF0min M' hM'norm hM'le with hbot | htop
    · left
      rw [eq_bot_iff]; intro y hyM
      have h1 : f.symm y ∈ M' := by show f (f.symm y) ∈ M; simpa using hyM
      rw [hbot, Subgroup.mem_bot] at h1
      have := congrArg f h1; simpa using this
    · right
      ext y
      constructor
      · exact fun hy => hMle hy
      · rintro ⟨x, hxF0, rfl⟩
        have : x ∈ M' := htop.symm ▸ hxF0
        exact this
  have hMin_comm : ∀ (M₁ M₂ : Subgroup V), M₁.Normal → M₂.Normal → M₁ ⊓ M₂ = ⊥ →
      ∀ a ∈ M₁, ∀ b ∈ M₂, a * b = b * a := by
    intro M₁ M₂ h1 h2 hinf a ha b hb
    have hc1 : a * b * a⁻¹ * b⁻¹ ∈ M₁ := by
      have h' : b * a⁻¹ * b⁻¹ ∈ M₁ := h1.conj_mem a⁻¹ (M₁.inv_mem ha) b
      simpa [_root_.mul_assoc] using M₁.mul_mem ha h'
    have hc2 : a * b * a⁻¹ * b⁻¹ ∈ M₂ := by
      have h' : a * b * a⁻¹ ∈ M₂ := h2.conj_mem b hb a
      exact M₂.mul_mem h' (M₂.inv_mem hb)
    have hc : a * b * a⁻¹ * b⁻¹ ∈ M₁ ⊓ M₂ := ⟨hc1, hc2⟩
    rw [hinf, Subgroup.mem_bot] at hc
    have h1' := congrArg (· * (b * a)) hc
    simpa [_root_.mul_assoc] using h1'
  -- Step 2: `sSup fam = ⊤` where `fam = {F0.map f | f : MulAut V}`.
  let fam : Set (Subgroup V) := {M | ∃ f : MulAut V, M = F0.map f.toMonoidHom}
  have hSup_top : sSup fam = ⊤ := by
    have hchar_sup : (sSup fam).Characteristic := by
      rw [Subgroup.characteristic_iff_comap_le]
      intro g
      have hle_map : sSup fam ≤ (sSup fam).map g.toMonoidHom := by
        refine sSup_le ?_
        rintro _ ⟨f, rfl⟩
        have hmem : F0.map (g.symm * f).toMonoidHom ∈ fam := ⟨g.symm * f, rfl⟩
        have hle : F0.map (g.symm * f).toMonoidHom ≤ sSup fam := le_sSup hmem
        intro x hx
        rcases hx with ⟨y, hyF0, rfl⟩
        refine ⟨g.symm (f y), hle ⟨y, hyF0, rfl⟩, by simp⟩
      intro x hx
      have hgx : g x ∈ (sSup fam).map g.toMonoidHom := hle_map hx
      rcases hgx with ⟨y, hy, hyx⟩
      rwa [← g.injective hyx]
    have hne : sSup fam ≠ ⊥ := by
      intro hbot
      apply hF0ne
      rw [eq_bot_iff, ← hbot]
      exact le_sSup ⟨1, by ext x; simp⟩
    exact (hchar (sSup fam) hchar_sup).resolve_left hne
  -- Step 3: Pick a maximal independent finite subset `s` of `fam`.
  let IsIndep (s : Finset (Subgroup V)) : Prop :=
    (∀ M ∈ s, M ∈ fam) ∧ (∀ M ∈ s, M ⊓ (s.erase M).sup id = ⊥)
  have hmem_mul_sup : ∀ (N₁ N₂ : Subgroup V), N₁.Normal → N₂.Normal →
      ∀ x ∈ N₁ ⊔ N₂, ∃ a ∈ N₁, ∃ b ∈ N₂, x = a * b := by
    intro N₁ N₂ h1 _h2 x hx
    let P : Subgroup V :=
      { carrier := {y | ∃ a ∈ N₁, ∃ b ∈ N₂, y = a * b}
        one_mem' := ⟨1, N₁.one_mem, 1, N₂.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * (b₁ * a₂ * b₁⁻¹), N₁.mul_mem ha₁ (h1.conj_mem a₂ ha₂ b₁),
            b₁ * b₂, N₂.mul_mem hb₁ hb₂, by group⟩
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨b⁻¹ * a⁻¹ * b, by simpa using h1.conj_mem a⁻¹ (N₁.inv_mem ha) b⁻¹,
            b⁻¹, N₂.inv_mem hb, by group⟩ }
    have hle : N₁ ⊔ N₂ ≤ P := sup_le
      (fun a ha => ⟨a, ha, 1, N₂.one_mem, by simp⟩)
      (fun b hb => ⟨1, N₁.one_mem, b, hb, by simp⟩)
    exact hle hx
  have hsup_two_norm : ∀ (N₁ N₂ : Subgroup V), N₁.Normal → N₂.Normal → (N₁ ⊔ N₂).Normal := by
    intro N₁ N₂ h1 h2
    constructor
    intro x hx g
    rcases hmem_mul_sup N₁ N₂ h1 h2 x hx with ⟨a, ha, b, hb, rfl⟩
    have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [this]
    exact (N₁ ⊔ N₂).mul_mem
      ((le_sup_left : N₁ ≤ N₁ ⊔ N₂) (h1.conj_mem a ha g))
      ((le_sup_right : N₂ ≤ N₁ ⊔ N₂) (h2.conj_mem b hb g))
  have hsup_norm : ∀ s : Finset (Subgroup V), (∀ M ∈ s, M.Normal) → (s.sup id).Normal := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert M t hMt ih =>
      intro hall
      rw [Finset.sup_insert]
      have hMn : M.Normal := hall M (Finset.mem_insert_self M t)
      have htn : (t.sup id).Normal := ih (fun N hN => hall N (Finset.mem_insert_of_mem hN))
      exact hsup_two_norm M (t.sup id) hMn htn
  have hInd_bound : ∀ s : Finset (Subgroup V), IsIndep s → s.card ≤ Fintype.card V := by
    intro s ⟨hfam, hind⟩
    have hne1 : ∀ M ∈ s, ∃ x : V, x ∈ M ∧ x ≠ 1 := by
      intro M hMs
      rcases hfam M hMs with ⟨f, rfl⟩
      have hne : F0.map f.toMonoidHom ≠ ⊥ := by
        intro hbot; apply hF0ne; rw [eq_bot_iff]; intro y hy
        have : f y ∈ (⊥ : Subgroup V) := hbot ▸ ⟨y, hy, rfl⟩
        exact f.injective (by simpa using this)
      by_contra hall; push Not at hall
      apply hne; rw [eq_bot_iff]; exact hall
    refine Finset.card_le_card_of_injOn
      (fun M => if hM : M ∈ s then Classical.choose (hne1 M hM) else 1)
      (fun _ _ => Finset.mem_univ _) ?_
    intro M₁ h1 M₂ h2 hEq
    have h1' : M₁ ∈ s := h1; have h2' : M₂ ∈ s := h2
    simp only [h1', h2', dite_true] at hEq
    by_contra hne
    have hx1 : Classical.choose (hne1 M₁ h1') ∈ M₁ := (Classical.choose_spec (hne1 M₁ h1')).1
    have hx1_ne : Classical.choose (hne1 M₁ h1') ≠ 1 := (Classical.choose_spec (hne1 M₁ h1')).2
    have hx2 : Classical.choose (hne1 M₁ h1') ∈ M₂ := hEq ▸ (Classical.choose_spec (hne1 M₂ h2')).1
    have hM2_le : M₂ ≤ (s.erase M₁).sup id :=
      Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨Ne.symm hne, h2'⟩)
    have hinf : Classical.choose (hne1 M₁ h1') ∈ M₁ ⊓ (s.erase M₁).sup id := ⟨hx1, hM2_le hx2⟩
    rw [hind M₁ h1', Subgroup.mem_bot] at hinf
    exact hx1_ne hinf
  -- Pick `s` of maximal cardinality among independent finsets
  have hEx_max : ∃ s : Finset (Subgroup V), IsIndep s ∧
      ∀ t : Finset (Subgroup V), IsIndep t → t.card ≤ s.card := by
    let C : Set ℕ := {k | ∃ s : Finset (Subgroup V), IsIndep s ∧ s.card = k}
    let Cf : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun k => k ∈ C)
    have hCf_ne : Cf.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
        ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
             fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩⟩⟩
    let kmax := Cf.max' hCf_ne
    have hkmax_mem : kmax ∈ C := (Finset.mem_filter.mp (Finset.max'_mem Cf hCf_ne)).2
    rcases hkmax_mem with ⟨s, hs, hscard⟩
    refine ⟨s, hs, fun t ht => ?_⟩
    rw [hscard]
    exact Finset.le_max' Cf t.card (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hInd_bound t ht)), ⟨t, ht, rfl⟩⟩)
  rcases hEx_max with ⟨s, ⟨hs_fam, hs_ind⟩, hs_max⟩
  have hs_norm : ∀ M ∈ s, M.Normal := fun M hM => by
    rcases hs_fam M hM with ⟨f, rfl⟩; exact hImg_norm f
  -- Prove `s.sup id = ⊤`!
  have hs_top : s.sup id = ⊤ := by
    by_contra hntop
    have hex : ∃ M ∈ fam, ¬ M ≤ s.sup id := by
      by_contra hall; push Not at hall
      have : sSup fam ≤ s.sup id := sSup_le hall
      rw [hSup_top] at this
      exact hntop (top_unique this)
    rcases hex with ⟨M, hMfam, hMnotle⟩
    rcases hMfam with ⟨fM, rfl⟩
    have hMn : (F0.map fM.toMonoidHom).Normal := hImg_norm fM
    have hPnorm : (s.sup id).Normal := hsup_norm s hs_norm
    have hMinf_norm : (F0.map fM.toMonoidHom ⊓ s.sup id).Normal := by
      letI : (F0.map fM.toMonoidHom).Normal := hMn
      letI : (s.sup id).Normal := hPnorm
      infer_instance
    have hMinf : F0.map fM.toMonoidHom ⊓ s.sup id = ⊥ := by
      rcases hImg_min fM (F0.map fM.toMonoidHom ⊓ s.sup id) hMinf_norm inf_le_left with hbot | htop
      · exact hbot
      · exfalso; apply hMnotle
        calc F0.map fM.toMonoidHom = F0.map fM.toMonoidHom ⊓ s.sup id := htop.symm
          _ ≤ s.sup id := inf_le_right
    have hMnotmem : F0.map fM.toMonoidHom ∉ s := fun h => hMnotle (Finset.le_sup (f := id) h)
    have hind_ins : IsIndep (insert (F0.map fM.toMonoidHom) s) := by
      refine ⟨fun N hN => ?_, fun N hN => ?_⟩
      · rcases Finset.mem_insert.mp hN with rfl | hNs
        · exact ⟨fM, rfl⟩
        · exact hs_fam N hNs
      · rcases Finset.mem_insert.mp hN with rfl | hNs
        · rw [Finset.erase_insert hMnotmem]; exact hMinf
        · have hne : N ≠ F0.map fM.toMonoidHom := fun h => hMnotmem (h ▸ hNs)
          rw [Finset.erase_insert_of_ne hne.symm, Finset.sup_insert]
          rw [eq_bot_iff]
          intro x ⟨hxN, hxMQ⟩
          have hQn : ((s.erase N).sup id).Normal :=
            hsup_norm (s.erase N) (fun K hK => hs_norm K (Finset.mem_of_mem_erase hK))
          rcases hmem_mul_sup (F0.map fM.toMonoidHom) ((s.erase N).sup id) hMn hQn x hxMQ with
            ⟨m, hm, q, hq, rfl⟩
          have hmP : m ∈ s.sup id := by
            have h1 : m * q ∈ s.sup id := Finset.le_sup (f := id) hNs hxN
            have h2 : q ∈ s.sup id :=
              (Finset.sup_mono (Finset.erase_subset N s) : (s.erase N).sup id ≤ s.sup id) hq
            have h3 := (s.sup id).mul_mem h1 ((s.sup id).inv_mem h2)
            simpa [_root_.mul_assoc] using h3
          have hm1 : m = 1 := by
            have : m ∈ F0.map fM.toMonoidHom ⊓ s.sup id := ⟨hm, hmP⟩
            rwa [hMinf, Subgroup.mem_bot] at this
          rw [hm1, _root_.one_mul] at hxN ⊢
          have : q ∈ N ⊓ (s.erase N).sup id := ⟨hxN, hq⟩
          rwa [hs_ind N hNs] at this
    have hle := hs_max (insert (F0.map fM.toMonoidHom) s) hind_ins
    rw [Finset.card_insert_of_notMem hMnotmem] at hle
    omega
  -- Step 4: Index `s` by `Fin n`, build `e : V ≃* (Fin n → F0)`.
  set n := s.card
  have hn_pos : 0 < n := by
    by_contra h0
    have hs_emp : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hs_emp, Finset.sup_empty] at hs_top
    apply hnonab; intro x y
    have hx : x = 1 := by
      have h : x ∈ (⊥ : Subgroup V) := hs_top.symm ▸ Subgroup.mem_top x
      exact h
    have hy : y = 1 := by
      have h : y ∈ (⊥ : Subgroup V) := hs_top.symm ▸ Subgroup.mem_top y
      exact h
    simp [hx, hy]
  haveI : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  let eIdx : Fin n ≃ {M : Subgroup V // M ∈ s} := (s.equivFin).symm
  let M_of (i : Fin n) : Subgroup V := (eIdx i).1
  have hM_mem : ∀ i : Fin n, M_of i ∈ s := fun i => (eIdx i).2
  have hM_inj : Function.Injective M_of := fun i j h => eIdx.injective (Subtype.ext h)
  let f_of (i : Fin n) : MulAut V := Classical.choose (hs_fam (M_of i) (hM_mem i))
  have hf_spec : ∀ i : Fin n, M_of i = F0.map (f_of i).toMonoidHom :=
    fun i => Classical.choose_spec (hs_fam (M_of i) (hM_mem i))
  let ι (i : Fin n) : F0 →* V := (f_of i).toMonoidHom.comp F0.subtype
  have hι_mem : ∀ (i : Fin n) (a : F0), ι i a ∈ M_of i := fun i a => by
    rw [hf_spec i]; exact ⟨a.1, a.2, rfl⟩
  have hι_comm : ∀ i j : Fin n, i ≠ j → ∀ a b : F0, ι i a * ι j b = ι j b * ι i a := by
    intro i j hne a b
    have hneM : M_of i ≠ M_of j := fun h => hne (hM_inj h)
    have hinf : M_of i ⊓ M_of j = ⊥ := by
      rw [eq_bot_iff]
      calc M_of i ⊓ M_of j ≤ M_of i ⊓ (s.erase (M_of i)).sup id :=
            inf_le_inf_left _ (Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨hneM.symm, hM_mem j⟩))
        _ = ⊥ := hs_ind (M_of i) (hM_mem i)
    exact hMin_comm (M_of i) (M_of j) (hs_norm _ (hM_mem i)) (hs_norm _ (hM_mem j)) hinf
      _ (hι_mem i a) _ (hι_mem j b)
  let Φ : (Fin n → F0) →* V := prodOfFin ι hι_comm
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro v hv
    ext k
    let v_rest : Fin n → F0 := fun i => if i = k then 1 else v i
    let v_k : Fin n → F0 := fun i => if i = k then v k else 1
    have hv_split : v = v_k * v_rest := by
      funext i; simp only [Pi.mul_apply, v_k, v_rest]; by_cases h : i = k <;> simp [h]
    have hmul : Φ v_k * Φ v_rest = 1 := by rw [← map_mul, ← hv_split]; exact hv
    have hvk : Φ v_k = ι k (v k) := prodOfFin_single ι hι_comm k (v k)
    have hrest_mem : Φ v_rest ∈ (s.erase (M_of k)).sup id := by
      have hlist : ∀ (l : List V), (∀ x ∈ l, x ∈ (s.erase (M_of k)).sup id) →
          l.prod ∈ (s.erase (M_of k)).sup id := by
        intro l
        induction l with
        | nil => intro _; exact Subgroup.one_mem _
        | cons a t ih =>
          intro h
          rw [List.prod_cons]
          exact Subgroup.mul_mem _ (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
      apply hlist
      intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      by_cases hik : i = k
      · simp [v_rest, hik]
      · simp only [v_rest, hik, ite_false]
        have hneM : M_of i ≠ M_of k := fun h => hik (hM_inj h)
        exact (Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨hneM, hM_mem i⟩)) (hι_mem i (v i))
    have hinv_mem : (ι k (v k))⁻¹ ∈ (s.erase (M_of k)).sup id := by
      have : (ι k (v k))⁻¹ = Φ v_rest := by
        rw [hvk] at hmul; exact inv_eq_of_mul_eq_one_right hmul
      rw [this]; exact hrest_mem
    have hinf_mem : (ι k (v k))⁻¹ ∈ M_of k ⊓ (s.erase (M_of k)).sup id :=
      ⟨(M_of k).inv_mem (hι_mem k (v k)), hinv_mem⟩
    rw [hs_ind (M_of k) (hM_mem k), Subgroup.mem_bot, inv_eq_one] at hinf_mem
    have h0 : (f_of k) (v k).1 = 1 := hinf_mem
    have h1 : (v k).1 = 1 := (f_of k).injective (h0.trans (map_one _).symm)
    exact h1
  have hΦ_surj : Function.Surjective Φ := by
    have hrange_top : Φ.range = ⊤ := by
      rw [eq_top_iff, ← hs_top]
      refine Finset.sup_le ?_
      intro M hM
      let i : Fin n := eIdx.symm ⟨M, hM⟩
      have hMi : M_of i = M := congrArg Subtype.val (eIdx.apply_symm_apply ⟨M, hM⟩)
      rw [← hMi, hf_spec i]
      rintro _ ⟨a, haF0, rfl⟩
      refine ⟨fun j => if j = i then ⟨a, haF0⟩ else 1, ?_⟩
      exact prodOfFin_single ι hι_comm i ⟨a, haF0⟩
    intro x
    have hx : x ∈ Φ.range := hrange_top.symm ▸ Subgroup.mem_top x
    exact hx
  let e : V ≃* (Fin n → F0) := (MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm
  -- Step 5: `F0` is nonabelian and simple, hence centreless!
  have hF0_nonab : ¬ ∀ a b : F0, a * b = b * a := by
    intro hab
    apply hnonab; intro x y
    apply e.injective
    rw [map_mul, map_mul]
    funext i; exact hab (e x i) (e y i)
  have hF0_simple : IsSimpleGroup F0 := by
    have hnt : Nontrivial F0 := by
      refine ⟨⟨1, ?_⟩⟩
      by_contra h
      apply hF0_nonab; intro a b
      have ha : a = 1 := by by_contra hne; exact h ⟨a, Ne.symm hne⟩
      have hb : b = 1 := by by_contra hne; exact h ⟨b, Ne.symm hne⟩
      simp [ha, hb]
    refine ⟨fun K hKnorm => ?_⟩
    let i0 : Fin n := ⟨0, hn_pos⟩
    let KV : Subgroup V := (K.map (ι i0))
    have hKV_le : KV ≤ M_of i0 := by
      rintro _ ⟨a, _, rfl⟩; exact hι_mem i0 a
    have hKV_norm : KV.Normal := by
      constructor
      intro x hx g
      rcases hx with ⟨a, haK, rfl⟩
      have hg : e (g * ι i0 a * g⁻¹) = fun j => if j = i0 then e g i0 * a * (e g i0)⁻¹ else 1 := by
        funext j
        rw [map_mul, map_mul, map_inv]
        have heι : ∀ j', e (ι i0 a) j' = if j' = i0 then a else 1 := fun j' => by
          have h1 : Φ (fun r => if r = i0 then a else 1) = ι i0 a := prodOfFin_single ι hι_comm i0 a
          have h2 : e (ι i0 a) = fun r => if r = i0 then a else 1 := by
            rw [← h1]; exact e.apply_symm_apply _
          exact congrFun h2 j'
        simp only [Pi.mul_apply, Pi.inv_apply, heι]
        by_cases hj : j = i0
        · simp [hj]
        · simp [hj]
      refine ⟨e g i0 * a * (e g i0)⁻¹, hKnorm.conj_mem a haK (e g i0), ?_⟩
      apply e.injective
      rw [hg]
      have h1 : Φ (fun r => if r = i0 then e g i0 * a * (e g i0)⁻¹ else 1) =
          ι i0 (e g i0 * a * (e g i0)⁻¹) := prodOfFin_single ι hι_comm i0 _
      rw [← h1]
      exact e.apply_symm_apply _
    have hmin_i0 := hImg_min (f_of i0) KV hKV_norm (by rwa [← hf_spec i0])
    rw [← hf_spec i0] at hmin_i0
    rcases hmin_i0 with hbot | htop
    · left
      rw [eq_bot_iff]; intro a haK
      have : ι i0 a ∈ (⊥ : Subgroup V) := hbot ▸ ⟨a, haK, rfl⟩
      have h1 : (f_of i0) a.1 = 1 := this
      exact Subtype.ext ((f_of i0).injective (h1.trans (map_one _).symm))
    · right
      rw [eq_top_iff]; intro a _
      have : ι i0 a ∈ KV := htop.symm ▸ hι_mem i0 a
      rcases this with ⟨b, hbK, hba⟩
      have h1 : b = a := Subtype.ext ((f_of i0).injective hba)
      rwa [← h1]
  have hF0_center : Subgroup.center F0 = ⊥ := by
    rcases hF0_simple.eq_bot_or_eq_top_of_normal (Subgroup.center F0) with hbot | htop
    · exact hbot
    · exfalso; apply hF0_nonab; intro a b
      have ha : a ∈ Subgroup.center F0 := htop.symm ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm
  -- Step 6: Every automorphism `α : MulAut V` permutes `{M_of i}`!
  have hsingle_eq : ∀ (i : Fin n) (x : V), x ∈ M_of i ↔ ∀ j : Fin n, j ≠ i → e x j = 1 := by
    intro i x
    constructor
    · intro hx j hji
      rw [hf_spec i] at hx
      rcases hx with ⟨a, haF0, rfl⟩
      have h1 : Φ (fun r => if r = i then ⟨a, haF0⟩ else 1) = (f_of i) a :=
        prodOfFin_single ι hι_comm i ⟨a, haF0⟩
      have h2 : e ((f_of i) a) = fun r => if r = i then ⟨a, haF0⟩ else 1 := by
        rw [← h1]; exact e.apply_symm_apply _
      change e ((f_of i) a) j = 1
      rw [h2]; simp [hji]
    · intro hzero
      have hx : e x = fun r => if r = i then e x i else 1 := by
        funext j; by_cases h : j = i
        · subst h; simp
        · simp [h, hzero j h]
      have h1 : x = Φ (fun r => if r = i then e x i else 1) := by
        apply e.injective
        conv_lhs => rw [hx]
        exact (e.apply_symm_apply _).symm
      rw [h1, prodOfFin_single]; exact hι_mem i (e x i)
  have hAut_perm : ∀ α : MulAut V, ∃ (π : Equiv.Perm (Fin n)) (φ : Fin n → MulAut F0),
      ∀ (v : Fin n → F0) (i : Fin n), e (α (e.symm v)) i = φ i (v (π⁻¹ i)) := by
    intro α
    have hmap_ex : ∀ i : Fin n, ∃ j : Fin n, (M_of i).map α.toMonoidHom = M_of j := by
      intro i
      let N := (M_of i).map α.toMonoidHom
      have hNnorm : N.Normal := Subgroup.Normal.map (hs_norm _ (hM_mem i)) α.toMonoidHom α.surjective
      have hNne : N ≠ ⊥ := by
        intro hbot
        have hMi_ne : M_of i ≠ ⊥ := by
          intro h0; apply hF0ne; rw [eq_bot_iff]; intro a ha
          have : (f_of i) a ∈ (⊥ : Subgroup V) := h0 ▸ (hf_spec i ▸ ⟨a, ha, rfl⟩)
          exact (f_of i).injective (by simpa using this)
        apply hMi_ne; rw [eq_bot_iff]; intro x hx
        have : α x ∈ (⊥ : Subgroup V) := hbot ▸ ⟨x, hx, rfl⟩
        exact α.injective (by simpa using this)
      have hN_min : ∀ K : Subgroup V, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
        intro K hKn hKle
        have h1 := hImg_min (α * f_of i) K hKn (by
          have hEq : F0.map (α * f_of i).toMonoidHom = N := by
            ext x; simp [N, hf_spec i, Subgroup.mem_map]
          rwa [hEq])
        have hEq : F0.map (α * f_of i).toMonoidHom = N := by
          ext x; simp [N, hf_spec i, Subgroup.mem_map]
        rwa [hEq] at h1
      have hex_j : ∃ j : Fin n, N ⊓ M_of j ≠ ⊥ := by
        by_contra hall; push Not at hall
        apply hNne; rw [eq_bot_iff]; intro x hxN
        apply e.injective; rw [map_one]; funext j
        have hcj : e x j ∈ Subgroup.center F0 := by
          rw [Subgroup.mem_center_iff]; intro b
          have hcomm_x := hMin_comm N (M_of j) hNnorm (hs_norm _ (hM_mem j)) (hall j)
            x hxN (ι j b) (hι_mem j b)
          have h1 := congrFun (congrArg e hcomm_x) j
          rw [map_mul, map_mul] at h1
          have heι : e (ι j b) j = b := by
            have h2 : Φ (fun r => if r = j then b else 1) = ι j b := prodOfFin_single ι hι_comm j b
            have h3 : e (ι j b) = fun r => if r = j then b else 1 := by
              rw [← h2]; exact e.apply_symm_apply _
            rw [h3]; simp
          simpa [heι] using h1.symm
        rw [hF0_center, Subgroup.mem_bot] at hcj
        exact hcj
      rcases hex_j with ⟨j, hj⟩
      have hinf_n : (N ⊓ M_of j).Normal := by
        letI : N.Normal := hNnorm
        letI : (M_of j).Normal := hs_norm _ (hM_mem j)
        infer_instance
      have h1 : N ⊓ M_of j = N := (hN_min _ hinf_n inf_le_left).resolve_left hj
      have h2 : N ⊓ M_of j = M_of j := by
        have hminj := hImg_min (f_of j) (N ⊓ M_of j) hinf_n (by rw [← hf_spec j]; exact inf_le_right)
        rw [← hf_spec j] at hminj
        exact hminj.resolve_left hj
      exact ⟨j, h1.symm.trans h2⟩
    let pfun : Fin n → Fin n := fun i => Classical.choose (hmap_ex i)
    have hp_spec : ∀ i : Fin n, (M_of i).map α.toMonoidHom = M_of (pfun i) :=
      fun i => Classical.choose_spec (hmap_ex i)
    have hp_inj : Function.Injective pfun := by
      intro i₁ i₂ hEq
      have h1 : (M_of i₁).map α.toMonoidHom = (M_of i₂).map α.toMonoidHom := by
        rw [hp_spec i₁, hp_spec i₂, hEq]
      apply hM_inj
      ext x
      constructor
      · intro hx
        have : α x ∈ (M_of i₂).map α.toMonoidHom := h1 ▸ ⟨x, hx, rfl⟩
        rcases this with ⟨y, hy, hxy⟩; rwa [← α.injective hxy]
      · intro hx
        have : α x ∈ (M_of i₁).map α.toMonoidHom := h1.symm ▸ ⟨x, hx, rfl⟩
        rcases this with ⟨y, hy, hxy⟩; rwa [← α.injective hxy]
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective pfun (Finite.injective_iff_bijective.mp hp_inj)
    have hπ_spec : ∀ i : Fin n, (M_of i).map α.toMonoidHom = M_of (π i) := hp_spec
    let mkSingle (k : Fin n) (a : F0) : V := e.symm (fun r => if r = k then a else 1)
    have hmk_mem : ∀ k a, mkSingle k a ∈ M_of k := fun k a => by
      rw [hsingle_eq]; intro j hjk; simp [mkSingle, hjk]
    let φfun (i : Fin n) (a : F0) : F0 := e (α (mkSingle (π⁻¹ i) a)) i
    have hα_single : ∀ (k : Fin n) (a : F0) (j : Fin n),
        e (α (mkSingle k a)) j = if j = π k then φfun (π k) a else 1 := by
      intro k a j
      have hmem : α (mkSingle k a) ∈ M_of (π k) := by
        rw [← hπ_spec k]; exact ⟨mkSingle k a, hmk_mem k a, rfl⟩
      by_cases hj : j = π k
      · subst hj; simp [φfun, Equiv.Perm.inv_def]
      · simp only [hj, ite_false]
        exact (hsingle_eq (π k) (α (mkSingle k a))).mp hmem j hj
    have hφ_mul : ∀ (i : Fin n) (a b : F0), φfun i (a * b) = φfun i a * φfun i b := by
      intro i a b
      have h1 : mkSingle (π⁻¹ i) (a * b) = mkSingle (π⁻¹ i) a * mkSingle (π⁻¹ i) b := by
        apply e.injective; rw [map_mul]; simp only [mkSingle, e.apply_symm_apply]
        funext j; simp only [Pi.mul_apply]; by_cases h : j = π.symm i <;> simp [h, Equiv.Perm.inv_def]
      simp only [φfun, h1, map_mul, Pi.mul_apply]
    have hφ_inj : ∀ i : Fin n, Function.Injective (φfun i) := by
      intro i a b hEq
      have h1 : α (mkSingle (π⁻¹ i) a) = α (mkSingle (π⁻¹ i) b) := by
        apply e.injective; funext j
        have ha := hα_single (π⁻¹ i) a j
        have hb := hα_single (π⁻¹ i) b j
        rw [ha, hb]
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hEq]
      have h2 := congrFun (congrArg e (α.injective h1)) (π⁻¹ i)
      simpa [mkSingle] using h2
    let φ (i : Fin n) : MulAut F0 :=
      MulEquiv.ofBijective
        ({ toFun := φfun i
           map_one' := by
             have : mkSingle (π⁻¹ i) 1 = 1 := by
               apply e.injective; simp only [mkSingle, e.apply_symm_apply, map_one]
               funext j; simp only [Pi.one_apply, ite_self]
             simp only [φfun, this, map_one, Pi.one_apply]
           map_mul' := hφ_mul i } : F0 →* F0)
        (Finite.injective_iff_bijective.mp (hφ_inj i))
    refine ⟨π, φ, fun v i => ?_⟩
    have hdecomp : e.symm v = (List.ofFn (fun k : Fin n => mkSingle k (v k))).prod := by
      have hmk : ∀ k : Fin n, mkSingle k (v k) = ι k (v k) := fun k => by
        change Φ (fun r => if r = k then v k else 1) = ι k (v k)
        exact prodOfFin_single ι hι_comm k (v k)
      simp_rw [hmk]; rfl
    rw [hdecomp, map_list_prod, map_list_prod]
    have hcomp : (List.ofFn (fun k : Fin n => e (α (mkSingle k (v k))))).prod i =
        (List.ofFn (fun k : Fin n => e (α (mkSingle k (v k))) i)).prod := by
      have hpi : ∀ (l : List (Fin n → F0)), l.prod i = (l.map (fun f => f i)).prod := by
        intro l; induction l with
        | nil => simp
        | cons f fs ih => simp [ih]
      rw [hpi, List.map_ofFn]; rfl
    rw [List.map_ofFn, List.map_ofFn]
    change (List.ofFn (fun k : Fin n => e (α (mkSingle k (v k))))).prod i = φ i (v (π⁻¹ i))
    rw [hcomp]
    have hprod := list_ofFn_prod_single n (fun k => e (α (mkSingle k (v k))) i) (π⁻¹ i) (fun k hk => by
      rw [hα_single k (v k) i]
      have hne : i ≠ π k := fun h => hk (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      simp [hne])
    rw [hprod]
    rfl
  exact ⟨F0, inferInstance, inferInstance, n, inferInstance, e, hF0_simple, hF0_nonab, hAut_perm⟩

end CharSimple

/-! ### Part 3: Published `[GZ, Lemma 4]` Interface for `S`-Orbits on Simple Factors of `V` -/

/-- Exact published `[GZ, Lemma 4]` trichotomy for an `S`-orbit `O ⊆ Fin n` of simple factors of
a nonabelian minimal normal `S`-subgroup `V ≃* (Fin n → F)` in a finite group with triality
`(D, σ, ρ)`.
The three published types of finite nonabelian `S`-simple groups with triality are:
1. `fixed`: a singleton `{i₀}` fixed pointwise by `σ` and `ρ`.
2. `triple`: a 3-element orbit `{i₁, i₂, i₃}` on which `σ = (12)` and `ρ = (123)` in suitable
   factor coordinates `c₁, c₂, c₃ : MulAut F`.
3. `paige`: a singleton `{i₀}` with graph triality whose associated Moufang loop `ℳ(V_O)` is
   simple and nonassociative. -/
inductive GZLemma4Orbit {D F : Type u} [Group D] [Group F]
    (T : TrialityData D) (V : Subgroup D)
    (hVσ : ∀ v ∈ V, T.σ v ∈ V) (hVρ : ∀ v ∈ V, T.ρ v ∈ V)
    {n : ℕ} (eV : V ≃* (Fin n → F)) (O : Set (Fin n)) : Prop
  | fixed (i₀ : Fin n) (hO : O = {i₀})
      (hσ : ∀ v : V, (∀ i ∉ O, eV v i = 1) → T.σ v.1 = v.1)
      (hρ : ∀ v : V, (∀ i ∉ O, eV v i = 1) → T.ρ v.1 = v.1) :
      GZLemma4Orbit T V hVσ hVρ eV O
  | triple (i₁ i₂ i₃ : Fin n) (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h13 : i₁ ≠ i₃)
      (hO : O = {i₁, i₂, i₃})
      (c₁ c₂ c₃ : MulAut F)
      (hσ_1 : ∀ v : V, c₁ (eV ⟨T.σ v.1, hVσ v.1 v.2⟩ i₁) = c₂ (eV v i₂))
      (hσ_2 : ∀ v : V, c₂ (eV ⟨T.σ v.1, hVσ v.1 v.2⟩ i₂) = c₁ (eV v i₁))
      (hσ_3 : ∀ v : V, c₃ (eV ⟨T.σ v.1, hVσ v.1 v.2⟩ i₃) = c₃ (eV v i₃))
      (hρ_1 : ∀ v : V, c₁ (eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ i₁) = c₃ (eV v i₃))
      (hρ_2 : ∀ v : V, c₂ (eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ i₂) = c₁ (eV v i₁))
      (hρ_3 : ∀ v : V, c₃ (eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ i₃) = c₂ (eV v i₂)) :
      GZLemma4Orbit T V hVσ hVρ eV O
  | paige (i₀ : Fin n) (hO : O = {i₀})
      (hnonassoc : ∃ x y z : V,
        (∀ i ∉ O, eV x i = 1) ∧ (∀ i ∉ O, eV y i = 1) ∧ (∀ i ∉ O, eV z i = 1) ∧
        x.1 ∈ T.Mset ∧ y.1 ∈ T.Mset ∧ z.1 ∈ T.Mset ∧
        ((T.ρ ((T.ρ x.1)⁻¹ * y.1 * (T.ρ (T.ρ x.1))⁻¹))⁻¹ * z.1 *
          (T.ρ (T.ρ ((T.ρ x.1)⁻¹ * y.1 * (T.ρ (T.ρ x.1))⁻¹)))⁻¹) ≠
        ((T.ρ x.1)⁻¹ * ((T.ρ y.1)⁻¹ * z.1 * (T.ρ (T.ρ y.1))⁻¹) * (T.ρ (T.ρ x.1))⁻¹))
      (hsimple : ∀ (Q_O : Type u) [MoufangLoop Q_O]
        (iso : Q_O ≃ {v : V // v.1 ∈ T.Mset ∧ ∀ i ∉ O, eV v i = 1}),
        (∀ a b : Q_O, (iso (a * b)).1.1 =
          (T.ρ (iso a).1.1)⁻¹ * (iso b).1.1 * (T.ρ (T.ρ (iso a).1.1))⁻¹) →
        ∀ K : NormalSubloop Q_O, K = ⊥ ∨ K = ⊤) :
      GZLemma4Orbit T V hVσ hVρ eV O

/-- The published `[GZ, Lemma 4]` hypothesis for a finite group with triality `(D, T)` and a
nonabelian minimal normal `S`-subgroup `V ≃* (Fin n → F)`: every `S`-orbit on `Fin n` is one of
the three `GZLemma4Orbit` types. -/
def GZLemma4 {D F : Type u} [Group D] [Group F] [Fintype F]
    (T : TrialityData D) (V : Subgroup D)
    (hVσ : ∀ v ∈ V, T.σ v ∈ V) (hVρ : ∀ v ∈ V, T.ρ v ∈ V)
    {n : ℕ} (eV : V ≃* (Fin n → F))
    (π_σ π_ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n,
    GZLemma4Orbit T V hVσ hVρ eV
      {j : Fin n | ∃ g ∈ Subgroup.closure ({π_σ, π_ρ} : Set (Equiv.Perm (Fin n))), g i = j}

/-! ### Part 4: Section 4.2 — Abelian Monolith Outside Nucleus ⇒ `AffineExtension` -/

/-- Helper: surjective Moufang loop homomorphism maps a `NormalSubloop` onto a `NormalSubloop`. -/
theorem normalSubloop_image_of_surj {Q₁ Q₂ : Type*} [MoufangLoop Q₁] [MoufangLoop Q₂]
    (φ : Q₁ → Q₂) (hφ : ∀ a b, φ (a * b) = φ a * φ b) (hsurj : Function.Surjective φ)
    (A : NormalSubloop Q₁) :
    ∃ B : NormalSubloop Q₂, B.carrier = φ '' A.carrier := by
  have h1 : φ 1 = 1 :=
    mul_left_cancel (x := φ 1) (by rw [← hφ, MoufangLoop.one_mul, MoufangLoop.mul_one])
  have hinv : ∀ x, φ x⁻¹ = (φ x)⁻¹ := fun x =>
    mul_left_cancel (x := φ x) (by rw [← hφ, mul_inv_self, mul_inv_self, h1])
  -- Wait: `φ '' A` is normal iff `φ(a) = φ(b) → ...`! Wait: `φ '' A` is ALWAYS a normal subloop
  -- when `φ` is a surjective homomorphism of Moufang loops! Wait: check `trans'` and `mul_congr'`!
  -- Actually, if `y₁ * y₂⁻¹ ∈ φ '' A`, then lift `y₁ = φ x₁`, `y₂ = φ x₂`? Careful: `x₁ * x₂⁻¹`
  -- might lie in `A * ker φ`, not `A`, so `φ(x₁ * x₂⁻¹) ∈ φ '' A` ONLY means `∃ a ∈ A, φ(x₁ * x₂⁻¹) = φ a`,
  -- i.e. `x₁ * x₂⁻¹ ∈ A * ker φ = comap φ (φ '' A)`!
  -- Let's check: does `a₁ * b₁⁻¹ = φ u` (`u ∈ A`) and `a₂ * b₂⁻¹ = φ v` (`v ∈ A`) imply
  -- `(a₁ * a₂) * (b₁ * b₂)⁻¹ ∈ φ '' A`?
  -- YES! Because `a₁ = φ u * b₁` and `a₂ = φ v * b₂`! Lift `b₁ = φ x₁` and `b₂ = φ x₂`!
  -- Then `a₁ = φ (u * x₁)` and `a₂ = φ (v * x₂)`, and `u * x₁` satisfies `(u * x₁) * x₁⁻¹ = u ∈ A`!
  -- And `(v * x₂) * x₂⁻¹ = v ∈ A`!
  -- By `A.mul_congr'`, `((u * x₁) * (v * x₂)) * (x₁ * x₂)⁻¹ ∈ A`!
  -- Apply `φ`: `(a₁ * a₂) * (b₁ * b₂)⁻¹ ∈ φ '' A`!!
  -- AND for `trans'`: if `a * b⁻¹ = φ u` (`u ∈ A`) and `b * c⁻¹ = φ v` (`v ∈ A`),
  -- lift `c = φ z`, then `b = φ (v * z)` and `a = φ (u * (v * z))`!
  -- Check `(u * (v * z)) * (v * z)⁻¹ = u ∈ A` and `(v * z) * z⁻¹ = v ∈ A`,
  -- so by `A.trans'`, `(u * (v * z)) * z⁻¹ ∈ A`! Apply `φ`: `a * c⁻¹ ∈ φ '' A`!!
  -- OH!! WHAT A 6-LINE PROOF!!
  refine ⟨{
    carrier := φ '' A.carrier
    one_mem' := ⟨1, A.one_mem, h1⟩
    inv_mem' := fun {y} ⟨x, hxA, hxy⟩ => ⟨x⁻¹, A.inv_mem hxA, by rw [hinv, hxy]⟩
    trans' := fun {a b c} ⟨u, huA, hu⟩ ⟨v, hvA, hv⟩ => by
      rcases hsurj c with ⟨z, rfl⟩
      have hb : b = φ (v * z) := by rw [hφ, hv, inv_mul_cancel_right]
      have ha : a = φ (u * (v * z)) := by rw [hφ, hu, ← hb, inv_mul_cancel_right]
      refine ⟨(u * (v * z)) * z⁻¹, A.trans' (b := v * z) ?_ ?_, ?_⟩
      · rw [MoufangLoop.mul_inv_cancel_right]; exact huA
      · rw [MoufangLoop.mul_inv_cancel_right]; exact hvA
      · rw [hφ, hinv, ← ha]
    mul_congr' := fun {a b c d} ⟨u, huA, hu⟩ ⟨v, hvA, hv⟩ => by
      rcases hsurj b with ⟨x, rfl⟩
      rcases hsurj d with ⟨y, rfl⟩
      have ha : a = φ (u * x) := by rw [hφ, hu, inv_mul_cancel_right]
      have hc : c = φ (v * y) := by rw [hφ, hv, inv_mul_cancel_right]
      refine ⟨((u * x) * (v * y)) * (x * y)⁻¹, A.mul_congr' ?_ ?_, ?_⟩
      · rw [MoufangLoop.mul_inv_cancel_right]; exact huA
      · rw [MoufangLoop.mul_inv_cancel_right]; exact hvA
      · rw [hφ, hinv, hφ, ← ha, ← hc, hφ]
  }, rfl⟩

/-- **Section 4.2 Main Theorem (`abelian_monolith_to_AffineExtension`)**:
Let `Q` be a finite minimal nonassociative Moufang loop with `Nucleus Q = {1}` and abelian monolith
`A`. Given its reduced enveloping group with triality `(D, T)` (`[GZ, §3 & Lemma 2]`) and
`[GZ, Lemma 4]` for its minimal normal `S`-subgroup `V`, `V` is elementary abelian of prime
exponent `p`, `U = M ∩ V` is a `ZMod p`-vector space, `G = Q / U` is a group, and `Q` admits an
explicit `AffineExtension Q G p U` with `U ⊈ Nucleus Q`. -/
theorem abelian_monolith_to_AffineExtension {Q : Type u} [MoufangLoop Q] [Fintype Q]
    (hmin : IsMinimalNonassoc Q)
    (hN1 : Nucleus Q = {1})
    (A : NormalSubloop Q) (hAne : A ≠ ⊥)
    (hAmono : ∀ K : NormalSubloop Q, K ≠ ⊥ → A.carrier ⊆ K.carrier)
    (hA_assoc : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Assoc a b c)
    (hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {D : Type u} [Group D] (T : TrialityData D)
    (eQ : Q ≃ T.M) (heQ_mul : ∀ a b : Q, eQ (a * b) = T.mulM (eQ a) (eQ b))
    (hL4 : ∀ (V : Subgroup D) (hVσ : ∀ v ∈ V, T.σ v ∈ V) (hVρ : ∀ v ∈ V, T.ρ v ∈ V)
      (F : Type u) [Group F] [Fintype F] [IsSimpleGroup F]
      (hF : ¬ ∀ a b : F, a * b = b * a)
      (n : ℕ) [NeZero n] (eV : V ≃* (Fin n → F))
      (π_σ π_ρ : Equiv.Perm (Fin n)),
      (∀ (v : V) (i : Fin n), ∃ φ : MulAut F, eV ⟨T.σ v.1, hVσ v.1 v.2⟩ i = φ (eV v (π_σ⁻¹ i))) →
      (∀ (v : V) (i : Fin n), ∃ φ : MulAut F, eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ i = φ (eV v (π_ρ⁻¹ i))) →
      GZLemma4 T V hVσ hVρ eV π_σ π_ρ) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G)
      (p : ℕ) (_ : Fact p.Prime)
      (U : Type u) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U)
      (E : AffineExtension Q G p U),
      ¬ ∀ w : U, E.e.symm (1, w) ∈ Nucleus Q := by
  classical
  -- Step 0: `(eQ 1).1 = 1` and `(eQ x⁻¹).1 = ((eQ x).1)⁻¹`.
  have he1_val : (eQ 1).1 = 1 := by
    have h := heQ_mul 1 1; rw [MoufangLoop.one_mul] at h
    have hval := congrArg Subtype.val h
    change (eQ 1).1 = (T.ρ (eQ 1).1)⁻¹ * (eQ 1).1 * (T.ρ (T.ρ (eQ 1).1))⁻¹ at hval
    have hcomm := T.comm_rho_M (eQ 1).2
    have h1 : (T.ρ (eQ 1).1)⁻¹ * (eQ 1).1 = (eQ 1).1 * (T.ρ (eQ 1).1)⁻¹ := by
      have := congrArg (fun t => (T.ρ (eQ 1).1)⁻¹ * t * (T.ρ (eQ 1).1)⁻¹) hcomm
      simpa [_root_.mul_assoc] using this
    have h2 : (T.ρ (eQ 1).1)⁻¹ * (T.ρ (T.ρ (eQ 1).1))⁻¹ = (eQ 1).1 := by
      have h' := T.rho_inv_mul_σ_rho (eQ 1).2
      rw [T.σ_ρ_eq, T.σ_mem_M (eQ 1).2, map_inv, map_inv] at h'; exact h'
    have hsq : (eQ 1).1 = (eQ 1).1 * (eQ 1).1 := by
      calc (eQ 1).1 = (T.ρ (eQ 1).1)⁻¹ * (eQ 1).1 * (T.ρ (T.ρ (eQ 1).1))⁻¹ := hval
        _ = (eQ 1).1 * ((T.ρ (eQ 1).1)⁻¹ * (T.ρ (T.ρ (eQ 1).1))⁻¹) := by rw [h1, _root_.mul_assoc]
        _ = (eQ 1).1 * (eQ 1).1 := by rw [h2]
    exact _root_.mul_left_cancel (a := (eQ 1).1) (by rw [_root_.mul_one]; exact hsq.symm)
  have he1 : eQ 1 = ⟨1, T.one_mem_M⟩ := Subtype.ext he1_val
  have he_inv_val : ∀ x : Q, (eQ x⁻¹).1 = ((eQ x).1)⁻¹ := fun x => by
    have h := congrArg Subtype.val (heQ_mul x x⁻¹)
    rw [mul_inv_self, he1_val] at h
    change (1 : D) = (T.ρ (eQ x).1)⁻¹ * (eQ x⁻¹).1 * (T.ρ (T.ρ (eQ x).1))⁻¹ at h
    have h2 : T.ρ (eQ x).1 * T.ρ (T.ρ (eQ x).1) = ((eQ x).1)⁻¹ := by
      have := congrArg (((eQ x).1)⁻¹ * ·) (T.triality_M (eQ x).2)
      simpa [_root_.mul_assoc] using this
    have h3 : (eQ x⁻¹).1 = T.ρ (eQ x).1 * T.ρ (T.ρ (eQ x).1) := by
      have := congrArg (fun t => T.ρ (eQ x).1 * t * T.ρ (T.ρ (eQ x).1)) h.symm
      simpa [_root_.mul_assoc] using this
    rw [h3, h2]
  -- Step 1: `D` is finite (Section 4.1, line 357).
  haveI : Finite T.M := Finite.of_equiv Q eQ
  haveI : Finite D := T.finite_of_finite_M
  letI instFinD : Fintype D := Fintype.ofFinite D
  have hDne : ∃ d : D, d ≠ 1 := by
    by_contra hall; push Not at hall
    apply hmin.1; intro x y z
    apply eQ.injective; apply Subtype.ext; rw [hall (eQ _).1, hall (eQ _).1]
  -- Step 2: Pick a minimal nontrivial normal `S`-subgroup `V ◁ D` (characteristically simple).
  obtain ⟨V, hVnorm, hVne, hVσ, hVρ, hVmin, hVchar⟩ := T.exists_minimal_normal_S_subgroup hDne
  let U_norm : NormalSubloop Q := T.normalSubloopOfNormalS eQ heQ_mul V hVnorm hVσ hVρ
  have hU_ne : U_norm ≠ ⊥ := by
    intro hbot
    rcases T.exists_ne_one_M_inter V hVnorm hVσ hVρ hVne with ⟨m, hmM, hmV, hm1⟩
    let q0 : Q := eQ.symm ⟨m, hmM⟩
    have hq0_U : q0 ∈ U_norm := by
      show (eQ q0).1 ∈ V; simp [q0, hmV]
    rw [hbot, NormalSubloop.mem_bot] at hq0_U
    have : (eQ q0).1 = 1 := by rw [hq0_U, he1_val]
    simp [q0] at this
    exact hm1 this
  have hA_le_U : A.carrier ⊆ U_norm.carrier := hAmono U_norm hU_ne
  -- Step 3: Prove `V` is ABELIAN using `[GZ, Lemma 4]` (Section 4.2, line 365)!
  have hV_ab : ∀ x y : V, x * y = y * x := by
    by_contra hVnonab
    obtain ⟨F, instGrpF, instFinF, n, instNz, eV, hFsimple, hFnonab, hVaut⟩ :=
      charSimple_nonabelian_decomp hVchar hVnonab
    let σV : MulAut V :=
      { toFun := fun x => ⟨T.σ x.1, hVσ x.1 x.2⟩
        invFun := fun x => ⟨T.σ x.1, hVσ x.1 x.2⟩
        left_inv := fun x => Subtype.ext (T.σ_apply_σ x.1)
        right_inv := fun x => Subtype.ext (T.σ_apply_σ x.1)
        map_mul' := fun x y => Subtype.ext (map_mul T.σ x.1 y.1) }
    let ρV : MulAut V :=
      { toFun := fun x => ⟨T.ρ x.1, hVρ x.1 x.2⟩
        invFun := fun x => ⟨T.ρ (T.ρ x.1), hVρ _ (hVρ x.1 x.2)⟩
        left_inv := fun x => Subtype.ext (T.ρ_apply_ρ_ρ x.1)
        right_inv := fun x => Subtype.ext (T.ρ_apply_ρ_ρ x.1)
        map_mul' := fun x y => Subtype.ext (map_mul T.ρ x.1 y.1) }
    obtain ⟨π_σ, φ_σ, hσ_coord⟩ := hVaut σV
    obtain ⟨π_ρ, φ_ρ, hρ_coord⟩ := hVaut ρV
    have hσ_coord' : ∀ (v : V) (j : Fin n), eV ⟨T.σ v.1, hVσ v.1 v.2⟩ j = φ_σ j (eV v (π_σ⁻¹ j)) :=
      fun v j => by simpa [σV] using hσ_coord (eV v) j
    have hρ_coord' : ∀ (v : V) (j : Fin n), eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ j = φ_ρ j (eV v (π_ρ⁻¹ j)) :=
      fun v j => by simpa [ρV] using hρ_coord (eV v) j
    have hL4_inst : GZLemma4 T V hVσ hVρ eV π_σ π_ρ :=
      hL4 V hVσ hVρ F hFnonab n eV π_σ π_ρ
        (fun v i => ⟨φ_σ i, hσ_coord' v i⟩)
        (fun v i => ⟨φ_ρ i, hρ_coord' v i⟩)
    -- Show every `a ∈ A` satisfies `(eQ a).1 = 1`!
    have hA_triv : ∀ a ∈ A, (eQ a).1 = 1 := by
      intro a haA
      have haV : (eQ a).1 ∈ V := hA_le_U haA
      suffices hall : ∀ i : Fin n, eV ⟨(eQ a).1, haV⟩ i = 1 by
        have h1 : eV ⟨(eQ a).1, haV⟩ = 1 := funext hall
        have h2 : (⟨(eQ a).1, haV⟩ : V) = 1 := eV.injective (h1.trans (map_one eV).symm)
        exact congrArg Subtype.val h2
      intro i0
      let O : Set (Fin n) :=
        {j : Fin n | ∃ g ∈ Subgroup.closure ({π_σ, π_ρ} : Set (Equiv.Perm (Fin n))), g i0 = j}
      have hi0_O : i0 ∈ O := ⟨1, Subgroup.one_mem _, rfl⟩
      have hO_σ : ∀ j, j ∈ O ↔ π_σ⁻¹ j ∈ O := fun j => by
        constructor
        · rintro ⟨g, hg, rfl⟩
          refine ⟨π_σ⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) hg, rfl⟩
        · rintro ⟨g, hg, hj⟩
          refine ⟨π_σ * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, ?_⟩
          show π_σ (g i0) = j; rw [hj, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have hO_ρ : ∀ j, j ∈ O ↔ π_ρ⁻¹ j ∈ O := fun j => by
        constructor
        · rintro ⟨g, hg, rfl⟩
          refine ⟨π_ρ⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) hg, rfl⟩
        · rintro ⟨g, hg, hj⟩
          refine ⟨π_ρ * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, ?_⟩
          show π_ρ (g i0) = j; rw [hj, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      let projV : V →* V :=
        { toFun := fun v => eV.symm (fun j => if j ∈ O then eV v j else 1)
          map_one' := by apply eV.injective; simp only [map_one, eV.apply_symm_apply]; funext j; simp
          map_mul' := fun x y => by
            apply eV.injective; simp only [map_mul, eV.apply_symm_apply]
            funext j; by_cases hj : j ∈ O <;> simp [hj] }
      have hproj_σ : ∀ v : V, ⟨T.σ (projV v).1, hVσ _ (projV v).2⟩ = projV ⟨T.σ v.1, hVσ v.1 v.2⟩ := by
        intro v; apply eV.injective; funext j
        rw [hσ_coord' (projV v) j]
        have hL : eV (projV v) (π_σ⁻¹ j) = if π_σ⁻¹ j ∈ O then eV v (π_σ⁻¹ j) else 1 := by
          simp [projV]
        have hR : eV (projV ⟨T.σ v.1, hVσ v.1 v.2⟩) j =
            if j ∈ O then eV ⟨T.σ v.1, hVσ v.1 v.2⟩ j else 1 := by simp [projV]
        rw [hL, hR]
        by_cases hj : j ∈ O
        · have hj' : π_σ⁻¹ j ∈ O := (hO_σ j).mp hj
          simp only [hj, hj', ↓reduceIte, hσ_coord' v j]
        · have hj' : π_σ⁻¹ j ∉ O := fun h => hj ((hO_σ j).mpr h)
          simp only [hj, hj', ↓reduceIte, map_one]
      have hproj_ρ : ∀ v : V, ⟨T.ρ (projV v).1, hVρ _ (projV v).2⟩ = projV ⟨T.ρ v.1, hVρ v.1 v.2⟩ := by
        intro v; apply eV.injective; funext j
        rw [hρ_coord' (projV v) j]
        have hL : eV (projV v) (π_ρ⁻¹ j) = if π_ρ⁻¹ j ∈ O then eV v (π_ρ⁻¹ j) else 1 := by
          simp [projV]
        have hR : eV (projV ⟨T.ρ v.1, hVρ v.1 v.2⟩) j =
            if j ∈ O then eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ j else 1 := by simp [projV]
        rw [hL, hR]
        by_cases hj : j ∈ O
        · have hj' : π_ρ⁻¹ j ∈ O := (hO_ρ j).mp hj
          simp only [hj, hj', ↓reduceIte, hρ_coord' v j]
        · have hj' : π_ρ⁻¹ j ∉ O := fun h => hj ((hO_ρ j).mpr h)
          simp only [hj, hj', ↓reduceIte, map_one]
      have hproj_M : ∀ v : V, v.1 ∈ T.Mset → (projV v).1 ∈ T.Mset := by
        intro v hvM
        have hmem := (T.M_inter_normal_S_eq V hVσ hVρ).subset ⟨hvM, v.2⟩
        rcases hmem with ⟨u, huV, huEq⟩
        refine ⟨(projV ⟨u, huV⟩).1, ?_⟩
        have h1 : (projV ⟨u, huV⟩)⁻¹ * projV ⟨T.σ u, hVσ u huV⟩ = projV v := by
          rw [← map_inv, ← map_mul]
          congr 1; exact Subtype.ext huEq.symm
        have h2 : (projV ⟨u, huV⟩).1⁻¹ * (projV ⟨T.σ u, hVσ u huV⟩).1 = (projV v).1 :=
          congrArg Subtype.val h1
        have h3 : T.σ (projV ⟨u, huV⟩).1 = (projV ⟨T.σ u, hVσ u huV⟩).1 :=
          congrArg Subtype.val (hproj_σ ⟨u, huV⟩)
        rw [← h3] at h2
        exact h2.symm
      -- Now apply `[GZ, Lemma 4]` to the orbit `O`!
      cases hL4_inst i0 with
      | fixed j0 hO_eq hσ_fix hρ_fix =>
        have hvO : ∀ j ∉ O, eV (projV ⟨(eQ a).1, haV⟩) j = 1 := by
          intro j hj; simp [projV, hj]
        have hM_O : (projV ⟨(eQ a).1, haV⟩).1 ∈ T.Mset := hproj_M _ (eQ a).2
        have hσ_eq : T.σ (projV ⟨(eQ a).1, haV⟩).1 = (projV ⟨(eQ a).1, haV⟩).1 :=
          hσ_fix _ hvO
        have hmemO : (projV ⟨(eQ a).1, haV⟩).1 = (T.ρ (projV ⟨(eQ a).1, haV⟩).1)⁻¹ *
            T.σ (T.ρ (projV ⟨(eQ a).1, haV⟩).1) := (T.rho_inv_mul_σ_rho hM_O).symm
        have hρ_eq : T.ρ (projV ⟨(eQ a).1, haV⟩).1 = (projV ⟨(eQ a).1, haV⟩).1 :=
          hρ_fix _ hvO
        rw [hρ_eq, hσ_eq, inv_mul_cancel] at hmemO
        have hproj1 : projV ⟨(eQ a).1, haV⟩ = 1 := Subtype.ext hmemO
        have hval := congrFun (congrArg eV hproj1) i0
        simpa [projV, hi0_O] using hval
      | triple i₁ i₂ i₃ h12 h23 h13 hO_eq c₁ c₂ c₃ hσ_1 hσ_2 hσ_3 hρ_1 hρ_2 hρ_3 =>
        let ψ : {u : Q // u ∈ U_norm} → F := fun u => c₂ (eV ⟨(eQ u.1).1, u.2⟩ i₂)
        have hψ1 : ψ ⟨1, U_norm.one_mem⟩ = 1 := by
          have h1 : (⟨(eQ 1).1, U_norm.one_mem⟩ : V) = 1 := Subtype.ext he1_val
          simp [ψ, h1]
        have hψ_mul : ∀ u w : {u : Q // u ∈ U_norm},
            ψ ⟨u.1 * w.1, U_norm.mul_mem u.2 w.2⟩ = ψ u * ψ w := by
          intro u w
          have huM : (eQ u.1).1 ∈ T.Mset := (eQ u.1).2
          have hσu : T.σ (eQ u.1).1 = ((eQ u.1).1)⁻¹ := T.σ_mem_M huM
          have h1 : (eQ (u.1 * w.1)).1 =
              (T.ρ (eQ u.1).1)⁻¹ * (eQ w.1).1 * (T.ρ (T.ρ (eQ u.1).1))⁻¹ :=
            congrArg Subtype.val (heQ_mul u.1 w.1)
          have hVeq : (⟨(eQ (u.1 * w.1)).1, U_norm.mul_mem u.2 w.2⟩ : V) =
              ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩⁻¹ * ⟨(eQ w.1).1, w.2⟩ *
              ⟨T.ρ (T.ρ (eQ u.1).1), hVρ _ (hVρ _ u.2)⟩⁻¹ := Subtype.ext h1
          simp only [ψ, hVeq, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
          have h_r2 : c₂ (eV ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩ i₂) = c₁ (eV ⟨(eQ u.1).1, u.2⟩ i₁) :=
            hρ_2 ⟨(eQ u.1).1, u.2⟩
          have h_rr2 : c₂ (eV ⟨T.ρ (T.ρ (eQ u.1).1), hVρ _ (hVρ _ u.2)⟩ i₂) =
              c₃ (eV ⟨(eQ u.1).1, u.2⟩ i₃) := by
            rw [hρ_2 ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩, hρ_1 ⟨(eQ u.1).1, u.2⟩]
          have h_c1 : c₁ (eV ⟨(eQ u.1).1, u.2⟩ i₁) = (c₂ (eV ⟨(eQ u.1).1, u.2⟩ i₂))⁻¹ := by
            have := hσ_2 ⟨(eQ u.1).1, u.2⟩
            have hsu : (⟨T.σ (eQ u.1).1, hVσ _ u.2⟩ : V) = ⟨(eQ u.1).1, u.2⟩⁻¹ := Subtype.ext hσu
            rw [hsu, map_inv, Pi.inv_apply, map_inv] at this
            exact this.symm
          have h_c3 : c₃ (eV ⟨(eQ u.1).1, u.2⟩ i₃) = 1 := by
            have hu_eq : (⟨(eQ u.1).1, u.2⟩ : V) =
                ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩⁻¹ * ⟨T.σ (T.ρ (eQ u.1).1), hVσ _ (hVρ _ u.2)⟩ :=
              Subtype.ext (T.rho_inv_mul_σ_rho huM).symm
            rw [hu_eq, map_mul, Pi.mul_apply, map_mul, map_inv, Pi.inv_apply, map_inv,
                hσ_3 ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩, inv_mul_cancel]
          rw [h_r2, h_rr2, h_c1, h_c3, _root_.inv_inv, _root_.inv_one, _root_.mul_one]
        have hψ_inv : ∀ u : {u : Q // u ∈ U_norm}, ψ ⟨u.1⁻¹, U_norm.inv_mem u.2⟩ = (ψ u)⁻¹ := by
          intro u
          have hVeq : (⟨(eQ u.1⁻¹).1, U_norm.inv_mem u.2⟩ : V) = ⟨(eQ u.1).1, u.2⟩⁻¹ :=
            Subtype.ext (he_inv_val u.1)
          simp only [ψ, hVeq, map_inv, Pi.inv_apply]
        have hψ_surj : Function.Surjective ψ := by
          intro x
          let v : V := eV.symm (fun j => if j = i₂ then c₂.symm x⁻¹ else 1)
          have hmM : v.1⁻¹ * T.σ v.1 ∈ T.Mset := ⟨v.1, rfl⟩
          have hmV : v.1⁻¹ * T.σ v.1 ∈ V := V.mul_mem (V.inv_mem v.2) (hVσ v.1 v.2)
          let q0 : Q := eQ.symm ⟨v.1⁻¹ * T.σ v.1, hmM⟩
          have hq0_U : q0 ∈ U_norm := by show (eQ q0).1 ∈ V; simp [q0, hmV]
          refine ⟨⟨q0, hq0_U⟩, ?_⟩
          have hq0_eq : (⟨(eQ q0).1, hq0_U⟩ : V) = v⁻¹ * ⟨T.σ v.1, hVσ v.1 v.2⟩ :=
            Subtype.ext (by simp [q0])
          simp only [ψ, hq0_eq, map_mul, Pi.mul_apply, map_mul, map_inv, Pi.inv_apply, map_inv,
            hσ_2 v]
          have hv1 : eV v i₁ = 1 := by simp [v, h12]
          have hv2 : eV v i₂ = c₂.symm x⁻¹ := by simp [v]
          rw [hv1, hv2, map_one, c₂.apply_symm_apply, _root_.inv_inv, _root_.mul_one]
        let B : Subgroup F :=
          { carrier := {y : F | ∃ a : Q, ∃ ha : a ∈ A, ψ ⟨a, hA_le_U ha⟩ = y}
            one_mem' := ⟨1, A.one_mem, hψ1⟩
            mul_mem' := fun {y₁ y₂} ⟨a₁, ha₁, hy₁⟩ ⟨a₂, ha₂, hy₂⟩ =>
              ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, by rw [hψ_mul ⟨a₁, hA_le_U ha₁⟩ ⟨a₂, hA_le_U ha₂⟩, hy₁, hy₂]⟩
            inv_mem' := fun {y} ⟨a, ha, hy⟩ =>
              ⟨a⁻¹, A.inv_mem ha, by rw [hψ_inv ⟨a, hA_le_U ha⟩, hy]⟩ }
        have hB_norm : B.Normal := by
          constructor
          rintro y ⟨a, ha, rfl⟩ g
          rcases hψ_surj g with ⟨u, rfl⟩
          refine ⟨(u.1 * a) * u.1⁻¹, A.conj_mem u.1 ha, ?_⟩
          rw [hψ_mul ⟨u.1 * a, U_norm.mul_mem u.2 (hA_le_U ha)⟩ ⟨u.1⁻¹, U_norm.inv_mem u.2⟩,
              hψ_mul u ⟨a, hA_le_U ha⟩, hψ_inv u]
        have hB_bot : B = ⊥ := by
          letI : B.Normal := hB_norm
          rcases hFsimple.eq_bot_or_eq_top_of_normal B with hbot | htop
          · exact hbot
          · exfalso; apply hFnonab; intro x y
            have hx : x ∈ B := htop.symm ▸ Subgroup.mem_top x
            have hy : y ∈ B := htop.symm ▸ Subgroup.mem_top y
            rcases hx with ⟨a₁, ha₁, rfl⟩
            rcases hy with ⟨a₂, ha₂, rfl⟩
            rw [← hψ_mul, ← hψ_mul]
            congr 1; exact Subtype.ext (hA_comm a₁ ha₁ a₂ ha₂)
        have h2_eq1 : c₂ (eV ⟨(eQ a).1, haV⟩ i₂) = 1 := by
          have : ψ ⟨a, haV⟩ ∈ B := ⟨a, haA, rfl⟩
          rwa [hB_bot, Subgroup.mem_bot] at this
        have h1_eq1 : c₁ (eV ⟨(eQ a).1, haV⟩ i₁) = 1 := by
          have := hσ_2 ⟨(eQ a).1, haV⟩
          have hsu : (⟨T.σ (eQ a).1, hVσ _ haV⟩ : V) = ⟨(eQ a).1, haV⟩⁻¹ :=
            Subtype.ext (T.σ_mem_M (eQ a).2)
          rw [hsu, map_inv, Pi.inv_apply, map_inv, h2_eq1, _root_.inv_one] at this
          exact this.symm
        have h3_eq1 : c₃ (eV ⟨(eQ a).1, haV⟩ i₃) = 1 := by
          have hu_eq : (⟨(eQ a).1, haV⟩ : V) =
              ⟨T.ρ (eQ a).1, hVρ _ haV⟩⁻¹ * ⟨T.σ (T.ρ (eQ a).1), hVσ _ (hVρ _ haV)⟩ :=
            Subtype.ext (T.rho_inv_mul_σ_rho (eQ a).2).symm
          rw [hu_eq, map_mul, Pi.mul_apply, map_mul, map_inv, Pi.inv_apply, map_inv,
              hσ_3 ⟨T.ρ (eQ a).1, hVρ _ haV⟩, inv_mul_cancel]
        have hi0_mem : i0 ∈ ({i₁, i₂, i₃} : Set (Fin n)) := hO_eq ▸ hi0_O
        rcases hi0_mem with rfl | rfl | rfl
        · exact c₁.injective (h1_eq1.trans (map_one c₁).symm)
        · exact c₂.injective (h2_eq1.trans (map_one c₂).symm)
        · exact c₃.injective (h3_eq1.trans (map_one c₃).symm)
      | paige j0 hO_eq hO_nonassoc hO_simple =>
        let S_O : Set Q := {q : Q | ∃ hq : q ∈ U_norm, ∀ j ∉ O, eV ⟨(eQ q).1, hq⟩ j = 1}
        have hSO_one : (1 : Q) ∈ S_O := by
          refine ⟨U_norm.one_mem, fun j _ => ?_⟩
          have h1 : (⟨(eQ 1).1, U_norm.one_mem⟩ : V) = 1 := Subtype.ext he1_val
          rw [h1, map_one]; rfl
        have hSO_mul : ∀ {x y : Q}, x ∈ S_O → y ∈ S_O → x * y ∈ S_O := by
          rintro x y ⟨hxU, hxO⟩ ⟨hyU, hyO⟩
          refine ⟨U_norm.mul_mem hxU hyU, fun j hj => ?_⟩
          have hmul_val : (eQ (x * y)).1 =
              (T.ρ (eQ x).1)⁻¹ * (eQ y).1 * (T.ρ (T.ρ (eQ x).1))⁻¹ :=
            congrArg Subtype.val (heQ_mul x y)
          have h1 : (⟨(eQ (x * y)).1, U_norm.mul_mem hxU hyU⟩ : V) =
              ⟨T.ρ (eQ x).1, hVρ _ hxU⟩⁻¹ * ⟨(eQ y).1, hyU⟩ *
              ⟨T.ρ (T.ρ (eQ x).1), hVρ _ (hVρ _ hxU)⟩⁻¹ := Subtype.ext hmul_val
          rw [h1, map_mul, map_mul, map_inv, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.inv_apply]
          have hr1 : eV ⟨T.ρ (eQ x).1, hVρ _ hxU⟩ j = 1 := by
            rw [hρ_coord' ⟨(eQ x).1, hxU⟩ j, hxO (π_ρ⁻¹ j) (fun h' => hj ((hO_ρ j).mpr h')), map_one]
          have hr2 : eV ⟨T.ρ (T.ρ (eQ x).1), hVρ _ (hVρ _ hxU)⟩ j = 1 := by
            rw [hρ_coord' ⟨T.ρ (eQ x).1, hVρ _ hxU⟩ j, hρ_coord' ⟨(eQ x).1, hxU⟩ (π_ρ⁻¹ j),
                hxO (π_ρ⁻¹ (π_ρ⁻¹ j)) (fun hm => hj ((hO_ρ j).mpr ((hO_ρ _).mpr hm))), map_one, map_one]
          rw [hr1, hyO j hj, hr2]; simp
        have hSO_inv : ∀ {x : Q}, x ∈ S_O → x⁻¹ ∈ S_O := by
          rintro x ⟨hxU, hxO⟩
          refine ⟨U_norm.inv_mem hxU, fun j hj => ?_⟩
          have h1 : (⟨(eQ x⁻¹).1, U_norm.inv_mem hxU⟩ : V) = ⟨(eQ x).1, hxU⟩⁻¹ :=
            Subtype.ext (he_inv_val x)
          rw [h1, map_inv, Pi.inv_apply, hxO j hj, _root_.inv_one]
        let instLoopSO : MoufangLoop {q : Q // q ∈ S_O} :=
          { mul := fun x y => ⟨x.1 * y.1, hSO_mul x.2 y.2⟩
            one := ⟨1, hSO_one⟩
            inv := fun x => ⟨x.1⁻¹, hSO_inv x.2⟩
            one_mul := fun x => Subtype.ext (MoufangLoop.one_mul x.1)
            mul_one := fun x => Subtype.ext (MoufangLoop.mul_one x.1)
            inv_mul_cancel_left := fun x y => Subtype.ext (MoufangLoop.inv_mul_cancel_left x.1 y.1)
            mul_inv_cancel_right := fun x y => Subtype.ext (MoufangLoop.mul_inv_cancel_right x.1 y.1)
            moufang := fun x y z => Subtype.ext (MoufangLoop.moufang x.1 y.1 z.1)
            moufang_left := fun x y z => Subtype.ext (MoufangLoop.moufang_left x.1 y.1 z.1) }
        let instLoopU : MoufangLoop {q : Q // q ∈ U_norm} :=
          { mul := fun x y => ⟨x.1 * y.1, U_norm.mul_mem x.2 y.2⟩
            one := ⟨1, U_norm.one_mem⟩
            inv := fun x => ⟨x.1⁻¹, U_norm.inv_mem x.2⟩
            one_mul := fun x => Subtype.ext (MoufangLoop.one_mul x.1)
            mul_one := fun x => Subtype.ext (MoufangLoop.mul_one x.1)
            inv_mul_cancel_left := fun x y => Subtype.ext (MoufangLoop.inv_mul_cancel_left x.1 y.1)
            mul_inv_cancel_right := fun x y => Subtype.ext (MoufangLoop.mul_inv_cancel_right x.1 y.1)
            moufang := fun x y z => Subtype.ext (MoufangLoop.moufang x.1 y.1 z.1)
            moufang_left := fun x y z => Subtype.ext (MoufangLoop.moufang_left x.1 y.1 z.1) }
        let isoO : {q : Q // q ∈ S_O} ≃ {v : V // v.1 ∈ T.Mset ∧ ∀ j ∉ O, eV v j = 1} :=
          { toFun := fun q => ⟨⟨(eQ q.1).1, q.2.1⟩, (eQ q.1).2, q.2.2⟩
            invFun := fun v => ⟨eQ.symm ⟨v.1.1, v.2.1⟩, ⟨by show (eQ _).1 ∈ V; simp [v.1.2],
              fun j hj => by
                have hsub : (⟨(eQ (eQ.symm ⟨v.1.1, v.2.1⟩)).1, by show (eQ _).1 ∈ V; simp [v.1.2]⟩ : V) = v.1 :=
                  Subtype.ext (by simp)
                rw [hsub]; exact v.2.2 j hj⟩⟩
            left_inv := fun q => Subtype.ext (by simp)
            right_inv := fun v => Subtype.ext (Subtype.ext (by simp)) }
        let π_O : {q : Q // q ∈ U_norm} → {q : Q // q ∈ S_O} :=
          fun u => isoO.symm ⟨projV ⟨(eQ u.1).1, u.2⟩, hproj_M _ (eQ u.1).2, fun j hj => by simp [projV, hj]⟩
        have hπO_val : ∀ u : {q : Q // q ∈ U_norm}, (eQ (π_O u).1).1 = (projV ⟨(eQ u.1).1, u.2⟩).1 :=
          fun u => by simp [π_O, isoO]
        have hπO_mul : ∀ u w : {q : Q // q ∈ U_norm}, π_O (u * w) = π_O u * π_O w := by
          intro u w
          apply Subtype.ext; apply eQ.injective; apply Subtype.ext
          rw [hπO_val (u * w)]
          have hmul_rhs : (eQ (π_O u * π_O w).1).1 =
              (T.ρ (eQ (π_O u).1).1)⁻¹ * (eQ (π_O w).1).1 * (T.ρ (T.ρ (eQ (π_O u).1).1))⁻¹ :=
            congrArg Subtype.val (heQ_mul (π_O u).1 (π_O w).1)
          rw [hmul_rhs, hπO_val u, hπO_val w]
          have hmul_lhs : (eQ (u * w).1).1 =
              (T.ρ (eQ u.1).1)⁻¹ * (eQ w.1).1 * (T.ρ (T.ρ (eQ u.1).1))⁻¹ :=
            congrArg Subtype.val (heQ_mul u.1 w.1)
          have hV1 : (⟨(eQ (u * w).1).1, (u * w).2⟩ : V) =
              ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩⁻¹ * ⟨(eQ w.1).1, w.2⟩ *
              ⟨T.ρ (T.ρ (eQ u.1).1), hVρ _ (hVρ _ u.2)⟩⁻¹ := Subtype.ext hmul_lhs
          have hV2 : projV ⟨(eQ (u * w).1).1, (u * w).2⟩ =
              (⟨T.ρ (projV ⟨(eQ u.1).1, u.2⟩).1, hVρ _ (projV _).2⟩)⁻¹ *
              projV ⟨(eQ w.1).1, w.2⟩ *
              (⟨T.ρ (T.ρ (projV ⟨(eQ u.1).1, u.2⟩).1), hVρ _ (hVρ _ (projV _).2)⟩)⁻¹ := by
            rw [hV1, map_mul, map_mul, map_inv, map_inv]
            have h1 := hproj_ρ ⟨(eQ u.1).1, u.2⟩
            have h2 := hproj_ρ ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩
            have h3 := hproj_ρ (projV ⟨(eQ u.1).1, u.2⟩)
            rw [h1, ← h2]
            have h4 : (⟨T.ρ (T.ρ (projV ⟨(eQ u.1).1, u.2⟩).1), hVρ _ (hVρ _ (projV _).2)⟩ : V) =
                ⟨T.ρ (projV ⟨T.ρ (eQ u.1).1, hVρ _ u.2⟩).1, hVρ _ (projV _).2⟩ :=
              Subtype.ext (congrArg (fun v : V => T.ρ v.1) h1)
            rw [h4]
          exact congrArg Subtype.val hV2
        have hπO_surj : Function.Surjective π_O := by
          intro y
          refine ⟨⟨y.1, y.2.1⟩, ?_⟩
          apply Subtype.ext; apply eQ.injective; apply Subtype.ext
          rw [hπO_val ⟨y.1, y.2.1⟩]
          suffices projV ⟨(eQ y.1).1, y.2.1⟩ = ⟨(eQ y.1).1, y.2.1⟩ from congrArg Subtype.val this
          apply eV.injective; funext j
          simp only [projV, MonoidHom.coe_mk, OneHom.coe_mk, eV.apply_symm_apply]
          by_cases hj : j ∈ O
          · simp [hj]
          · simp [hj, y.2.2 j hj]
        let A_in_U : NormalSubloop {q : Q // q ∈ U_norm} :=
          { carrier := {u | u.1 ∈ A}
            one_mem' := A.one_mem
            inv_mem' := fun {u} hu => A.inv_mem hu
            trans' := fun {a b c} h1 h2 => A.trans' h1 h2
            mul_congr' := fun {a b c d} h1 h2 => A.mul_congr' h1 h2 }
        obtain ⟨B_O, hBO_eq⟩ := normalSubloop_image_of_surj π_O hπO_mul hπO_surj A_in_U
        have hBO_cases := hO_simple {q : Q // q ∈ S_O} isoO
          (fun x y => congrArg Subtype.val (heQ_mul x.1 y.1)) B_O
        have hBO_bot : B_O = ⊥ := by
          rcases hBO_cases with hbot | htop
          · exact hbot
          · exfalso
            rcases hO_nonassoc with ⟨x, y, z, hxO, hyO, hzO, hxM, hyM, hzM, hne⟩
            let qx : {q : Q // q ∈ S_O} := isoO.symm ⟨x, hxM, hxO⟩
            let qy : {q : Q // q ∈ S_O} := isoO.symm ⟨y, hyM, hyO⟩
            let qz : {q : Q // q ∈ S_O} := isoO.symm ⟨z, hzM, hzO⟩
            have hmemx : qx ∈ B_O.carrier := htop.symm ▸ NormalSubloop.mem_top
            have hmemy : qy ∈ B_O.carrier := htop.symm ▸ NormalSubloop.mem_top
            have hmemz : qz ∈ B_O.carrier := htop.symm ▸ NormalSubloop.mem_top
            rw [hBO_eq] at hmemx hmemy hmemz
            rcases hmemx with ⟨ux, huxA, hux_eq⟩
            rcases hmemy with ⟨uy, huyA, huy_eq⟩
            rcases hmemz with ⟨uz, huzA, huz_eq⟩
            have hass : Assoc qx qy qz := by
              rw [← hux_eq, ← huy_eq, ← huz_eq]
              unfold Assoc
              rw [← hπO_mul, ← hπO_mul, ← hπO_mul, ← hπO_mul]
              congr 1; exact Subtype.ext (hA_assoc ux.1 huxA uy.1 huyA uz.1 huzA)
            have hval := congrArg (fun q : {q : Q // q ∈ S_O} => (eQ q.1).1) hass
            have hqx : (eQ qx.1).1 = x.1 := by simp [qx, isoO]
            have hqy : (eQ qy.1).1 = y.1 := by simp [qy, isoO]
            have hqz : (eQ qz.1).1 = z.1 := by simp [qz, isoO]
            have hmul1 : (eQ ((qx * qy) * qz).1).1 =
                (T.ρ ((T.ρ x.1)⁻¹ * y.1 * (T.ρ (T.ρ x.1))⁻¹))⁻¹ * z.1 *
                (T.ρ (T.ρ ((T.ρ x.1)⁻¹ * y.1 * (T.ρ (T.ρ x.1))⁻¹)))⁻¹ := by
              change (eQ ((qx.1 * qy.1) * qz.1)).1 = _
              simp only [heQ_mul, TrialityData.mulM, hqx, hqy, hqz]
            have hmul2 : (eQ (qx * (qy * qz)).1).1 =
                (T.ρ x.1)⁻¹ * ((T.ρ y.1)⁻¹ * z.1 * (T.ρ (T.ρ y.1))⁻¹) * (T.ρ (T.ρ x.1))⁻¹ := by
              change (eQ (qx.1 * (qy.1 * qz.1))).1 = _
              simp only [heQ_mul, TrialityData.mulM, hqx, hqy, hqz]
            exact hne (hmul1.symm.trans (hval.trans hmul2))
        have ha_mem : π_O ⟨a, haV⟩ ∈ B_O := by
          change π_O ⟨a, haV⟩ ∈ B_O.carrier; rw [hBO_eq]; exact ⟨⟨a, haV⟩, haA, rfl⟩
        rw [hBO_bot, NormalSubloop.mem_bot] at ha_mem
        have hval := congrArg (fun q : {q : Q // q ∈ S_O} => (eQ q.1).1) ha_mem
        change (eQ (π_O ⟨a, haV⟩).1).1 = (eQ 1).1 at hval
        rw [hπO_val ⟨a, haV⟩, he1_val] at hval
        have hproj1 : projV ⟨(eQ a).1, haV⟩ = 1 := Subtype.ext hval
        have hvi0 := congrFun (congrArg eV hproj1) i0
        simpa [projV, hi0_O] using hvi0
    apply hAne
    ext a
    rw [NormalSubloop.mem_bot]
    constructor
    · intro ha
      exact eQ.injective (Subtype.ext ((hA_triv a ha).trans he1_val.symm))
    · rintro rfl; exact A.one_mem
  -- Step 4: `V` is finite, nontrivial, abelian, characteristically simple ⇒ elementary abelian!
  have hV_nt : ∃ v : V, v ≠ 1 := by
    by_contra hall; push Not at hall
    apply hVne; rw [eq_bot_iff]; intro x hx; exact congrArg Subtype.val (hall ⟨x, hx⟩)
  obtain ⟨p, hp_prime, hV_exp⟩ := charSimple_abelian_prime_exp hVchar hV_nt hV_ab
  have : Fact p.Prime := ⟨hp_prime⟩
  -- On `U_norm`, loop multiplication equals group multiplication in `V` (since `V` is abelian!)
  have hU_mul_eq : ∀ u w : {u : Q // u ∈ U_norm},
      (eQ (u.1 * w.1)).1 = (eQ u.1).1 * (eQ w.1).1 := by
    intro u w
    have h := congrArg Subtype.val (heQ_mul u.1 w.1)
    change (eQ (u.1 * w.1)).1 = (T.ρ (eQ u.1).1)⁻¹ * (eQ w.1).1 * (T.ρ (T.ρ (eQ u.1).1))⁻¹ at h
    have hcomm : (T.ρ (eQ u.1).1)⁻¹ * (eQ w.1).1 = (eQ w.1).1 * (T.ρ (eQ u.1).1)⁻¹ :=
      congrArg Subtype.val (hV_ab ⟨(T.ρ (eQ u.1).1)⁻¹, V.inv_mem (hVρ _ u.2)⟩ ⟨(eQ w.1).1, w.2⟩)
    have h2 : (T.ρ (eQ u.1).1)⁻¹ * (T.ρ (T.ρ (eQ u.1).1))⁻¹ = (eQ u.1).1 := by
      have h' := T.rho_inv_mul_σ_rho (eQ u.1).2
      rw [T.σ_ρ_eq, T.σ_mem_M (eQ u.1).2, map_inv, map_inv] at h'; exact h'
    have hcomm2 : (eQ w.1).1 * (eQ u.1).1 = (eQ u.1).1 * (eQ w.1).1 :=
      congrArg Subtype.val (hV_ab ⟨(eQ w.1).1, w.2⟩ ⟨(eQ u.1).1, u.2⟩)
    calc (eQ (u.1 * w.1)).1
        = (T.ρ (eQ u.1).1)⁻¹ * (eQ w.1).1 * (T.ρ (T.ρ (eQ u.1).1))⁻¹ := h
      _ = (eQ w.1).1 * ((T.ρ (eQ u.1).1)⁻¹ * (T.ρ (T.ρ (eQ u.1).1))⁻¹) := by rw [hcomm, _root_.mul_assoc]
      _ = (eQ w.1).1 * (eQ u.1).1 := by rw [h2]
      _ = (eQ u.1).1 * (eQ w.1).1 := hcomm2
  -- Give `{u : Q // u ∈ U_norm}` a `CommGroup` structure matching multiplication in `V`
  let instCommU : CommGroup {u : Q // u ∈ U_norm} :=
    { mul := fun u w => ⟨u.1 * w.1, U_norm.mul_mem u.2 w.2⟩
      one := ⟨1, U_norm.one_mem⟩
      inv := fun u => ⟨u.1⁻¹, U_norm.inv_mem u.2⟩
      mul_assoc := fun u v w => Subtype.ext (eQ.injective (Subtype.ext (by
        show (eQ ((u.1 * v.1) * w.1)).1 = (eQ (u.1 * (v.1 * w.1))).1
        rw [hU_mul_eq ⟨u.1 * v.1, U_norm.mul_mem u.2 v.2⟩ w, hU_mul_eq u v,
            hU_mul_eq u ⟨v.1 * w.1, U_norm.mul_mem v.2 w.2⟩, hU_mul_eq v w, _root_.mul_assoc])))
      one_mul := fun u => Subtype.ext (MoufangLoop.one_mul u.1)
      mul_one := fun u => Subtype.ext (MoufangLoop.mul_one u.1)
      inv_mul_cancel := fun u => Subtype.ext (inv_mul_self u.1)
      mul_comm := fun u w => Subtype.ext (eQ.injective (Subtype.ext (by
        show (eQ (u.1 * w.1)).1 = (eQ (w.1 * u.1)).1
        rw [hU_mul_eq u w, hU_mul_eq w u]
        exact congrArg Subtype.val (hV_ab ⟨(eQ u.1).1, u.2⟩ ⟨(eQ w.1).1, w.2⟩)))) }
  have hU_mul_sub : ∀ u w : {u : Q // u ∈ U_norm}, (eQ (u * w).1).1 = (eQ u.1).1 * (eQ w.1).1 :=
    fun u w => hU_mul_eq u w
  have hU_inv_sub : ∀ u : {u : Q // u ∈ U_norm}, (eQ u⁻¹.1).1 = ((eQ u.1).1)⁻¹ :=
    fun u => he_inv_val u.1
  let U_add := Additive {u : Q // u ∈ U_norm}
  let instAddCommU : AddCommGroup U_add := inferInstance
  let instFinU : Fintype U_add := inferInstance
  have hU_exp : ∀ u : {u : Q // u ∈ U_norm}, u ^ p = 1 := by
    intro u
    have he_pow : ∀ k : ℕ, (eQ (u ^ k).1).1 = ((eQ u.1).1) ^ k := by
      intro k; induction k with
      | zero => simp only [pow_zero]; exact he1_val
      | succ k ih =>
        show (eQ ((u ^ k).1 * u.1)).1 = _
        rw [hU_mul_eq (u ^ k) u, ih, pow_succ]
    apply Subtype.ext; apply eQ.injective; apply Subtype.ext
    rw [he_pow p]
    have hv := congrArg Subtype.val (hV_exp ⟨(eQ u.1).1, u.2⟩)
    exact hv.trans he1_val.symm
  let instModU : Module (ZMod p) U_add :=
    moduleZModOfPrimeExp p (fun a => by
      change Additive.ofMul (Additive.toMul a ^ p) = Additive.ofMul 1
      rw [hU_exp])
  -- `G := LoopQuotient U_norm` is a finite group!
  let G := LoopQuotient U_norm
  have hG_assoc : IsAssociative G := hmin.2 U_norm hU_ne
  let instGrpG : Group G := LoopQuotient.toGroup hG_assoc
  let instFinG : Fintype G := inferInstance
  -- Coset representatives `r : G → Q` with `r 1 = 1` and `LoopQuotient.mk U_norm (r g) = g`
  let r : G → Q := fun g =>
    if g = 1 then 1 else Classical.choose (LoopQuotient.mk_surjective U_norm g)
  have hr_one : r 1 = 1 := by simp [r]
  have hr_mk : ∀ g : G, LoopQuotient.mk U_norm (r g) = g := by
    intro g; by_cases h : g = 1
    · subst h; simp [r]
    · simp [r, h, Classical.choose_spec (LoopQuotient.mk_surjective U_norm g)]
  -- Bijection `eAff : Q ≃ G × U_add` with `eAff.symm (g, a) = r g * a`
  have hcoord_mem : ∀ x : Q, (r (LoopQuotient.mk U_norm x))⁻¹ * x ∈ U_norm := by
    intro x
    rw [← LoopQuotient.mk_eq_one_iff, LoopQuotient.mk_mul, LoopQuotient.mk_inv, hr_mk]
    exact inv_mul_self _
  let eAff : Q ≃ G × U_add :=
    { toFun := fun x => (LoopQuotient.mk U_norm x,
        Additive.ofMul ⟨(r (LoopQuotient.mk U_norm x))⁻¹ * x, hcoord_mem x⟩)
      invFun := fun ⟨g, a⟩ => r g * (Additive.toMul a).1
      left_inv := fun x => by simp [mul_inv_cancel_left]
      right_inv := fun ⟨g, a⟩ => by
        have hmk : LoopQuotient.mk U_norm (r g * (Additive.toMul a).1) = g := by
          rw [LoopQuotient.mk_mul, hr_mk, (LoopQuotient.mk_eq_one_iff U_norm).mpr (Additive.toMul a).2,
              MoufangLoop.mul_one]
        apply Prod.ext hmk
        apply Additive.toMul.injective; apply Subtype.ext
        change (r (LoopQuotient.mk U_norm (r g * (Additive.toMul a).1)))⁻¹ *
          (r g * (Additive.toMul a).1) = (Additive.toMul a).1
        rw [hmk, MoufangLoop.inv_mul_cancel_left] }
  have heAff_one : eAff 1 = (1, 0) := by
    apply eAff.symm.injective
    rw [eAff.symm_apply_apply]
    change (1 : Q) = r 1 * 1
    rw [hr_one, MoufangLoop.one_mul]
  let coord (g h : G) (a b : {u : Q // u ∈ U_norm}) : {u : Q // u ∈ U_norm} :=
    Additive.toMul (eAff ((r g * a.1) * (r h * b.1))).2
  have hcoord_spec : ∀ g h a b,
      (r g * a.1) * (r h * b.1) = r (g * h) * (coord g h a b).1 := by
    intro g h a b
    have hmk : LoopQuotient.mk U_norm ((r g * a.1) * (r h * b.1)) = g * h := by
      rw [LoopQuotient.mk_mul, LoopQuotient.mk_mul, LoopQuotient.mk_mul, hr_mk, hr_mk,
          (LoopQuotient.mk_eq_one_iff U_norm).mpr a.2, (LoopQuotient.mk_eq_one_iff U_norm).mpr b.2,
          MoufangLoop.mul_one, MoufangLoop.mul_one]
    have heq := eAff.symm_apply_apply ((r g * a.1) * (r h * b.1))
    change r (LoopQuotient.mk U_norm ((r g * a.1) * (r h * b.1))) * (coord g h a b).1 =
      (r g * a.1) * (r h * b.1) at heq
    rw [hmk] at heq
    exact heq.symm
  -- Key `D`-expansion formula (line 374):
  -- `(eQ (coord g h a b).1).1 = P_D(a) * Q_D(b) * B_D` inside `V`!
  have hD_expand : ∀ (g h : G) (a b : {u : Q // u ∈ U_norm}),
      let A1 := T.ρ (eQ (r (g * h))).1 * (eQ (r g)).1
      let A2 := T.ρ (T.ρ (eQ (r g)).1) * (T.ρ (eQ (r h)).1)⁻¹
      let A3 := (T.ρ (T.ρ (eQ (r h)).1))⁻¹ * T.ρ (eQ (r g)).1
      let A4 := (eQ (r g)).1 * T.ρ (T.ρ (eQ (r (g * h))).1)
      (eQ (coord g h a b).1).1 =
        ((A1 * (T.ρ (eQ a.1).1)⁻¹ * A1⁻¹) *
         ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (A1 * A2 * A3)⁻¹)) *
        ((A1 * A2) * (eQ b.1).1 * (A1 * A2)⁻¹) *
        (A1 * A2 * A3 * A4) := by
    intro g h a b
    dsimp only
    set A1 := T.ρ (eQ (r (g * h))).1 * (eQ (r g)).1
    set A2 := T.ρ (T.ρ (eQ (r g)).1) * (T.ρ (eQ (r h)).1)⁻¹
    set A3 := (T.ρ (T.ρ (eQ (r h)).1))⁻¹ * T.ρ (eQ (r g)).1
    set A4 := (eQ (r g)).1 * T.ρ (T.ρ (eQ (r (g * h))).1)
    have h1 := congrArg (fun q => (eQ q).1) (hcoord_spec g h a b)
    rw [congrArg Subtype.val (heQ_mul (r (g * h)) (coord g h a b).1)] at h1
    change (eQ ((r g * a.1) * (r h * b.1))).1 =
      (T.ρ (eQ (r (g * h))).1)⁻¹ * (eQ (coord g h a b).1).1 * (T.ρ (T.ρ (eQ (r (g * h))).1))⁻¹ at h1
    have h2 : (eQ (coord g h a b).1).1 =
        T.ρ (eQ (r (g * h))).1 * (eQ ((r g * a.1) * (r h * b.1))).1 * T.ρ (T.ρ (eQ (r (g * h))).1) := by
      rw [h1]; group
    have hmul_xy := congrArg Subtype.val (heQ_mul (r g * a.1) (r h * b.1))
    have hmul_x := congrArg Subtype.val (heQ_mul (r g) a.1)
    have hmul_y := congrArg Subtype.val (heQ_mul (r h) b.1)
    change (eQ ((r g * a.1) * (r h * b.1))).1 =
      (T.ρ (eQ (r g * a.1)).1)⁻¹ * (eQ (r h * b.1)).1 * (T.ρ (T.ρ (eQ (r g * a.1)).1))⁻¹ at hmul_xy
    change (eQ (r g * a.1)).1 = (T.ρ (eQ (r g)).1)⁻¹ * (eQ a.1).1 * (T.ρ (T.ρ (eQ (r g)).1))⁻¹ at hmul_x
    change (eQ (r h * b.1)).1 = (T.ρ (eQ (r h)).1)⁻¹ * (eQ b.1).1 * (T.ρ (T.ρ (eQ (r h)).1))⁻¹ at hmul_y
    have hρx_inv : (T.ρ (eQ (r g * a.1)).1)⁻¹ =
        (eQ (r g)).1 * (T.ρ (eQ a.1).1)⁻¹ * T.ρ (T.ρ (eQ (r g)).1) := by
      rw [hmul_x, map_mul, map_mul, map_inv, map_inv, T.ρ_apply_ρ_ρ,
          _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.inv_inv, _root_.inv_inv, _root_.mul_assoc]
    have hρ2x_inv : (T.ρ (T.ρ (eQ (r g * a.1)).1))⁻¹ =
        T.ρ (eQ (r g)).1 * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (eQ (r g)).1 := by
      rw [hmul_x, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_inv, map_inv,
          T.ρ_apply_ρ_ρ, _root_.mul_inv_rev, _root_.mul_inv_rev,
          _root_.inv_inv, _root_.inv_inv, _root_.mul_assoc]
    rw [h2, hmul_xy, hρx_inv, hmul_y, hρ2x_inv]
    have hv_b : (A1 * A2) * (eQ b.1).1 * (A1 * A2)⁻¹ ∈ V := hVnorm.conj_mem _ b.2 (A1 * A2)
    have hv_a2 : (A1 * A2 * A3) * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (A1 * A2 * A3)⁻¹ ∈ V :=
      hVnorm.conj_mem _ (V.inv_mem (hVρ _ (hVρ _ a.2))) (A1 * A2 * A3)
    have hcomm_ba : ((A1 * A2) * (eQ b.1).1 * (A1 * A2)⁻¹) *
        ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) =
        ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) *
        ((A1 * A2) * (eQ b.1).1 * (A1 * A2)⁻¹) :=
      congrArg Subtype.val (hV_ab ⟨_, hv_b⟩ ⟨_, hv_a2⟩)
    have hlhs : T.ρ (eQ (r (g * h))).1 *
        ((eQ (r g)).1 * (T.ρ (eQ a.1).1)⁻¹ * T.ρ (T.ρ (eQ (r g)).1) *
         ((T.ρ (eQ (r h)).1)⁻¹ * (eQ b.1).1 * (T.ρ (T.ρ (eQ (r h)).1))⁻¹) *
         (T.ρ (eQ (r g)).1 * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (eQ (r g)).1)) *
        T.ρ (T.ρ (eQ (r (g * h))).1) =
        (A1 * (T.ρ (eQ a.1).1)⁻¹ * A1⁻¹) *
        (((A1 * A2) * (eQ b.1).1 * (A1 * A2)⁻¹) *
         ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a.1).1))⁻¹ * (A1 * A2 * A3)⁻¹)) *
        (A1 * A2 * A3 * A4) := by
      simp only [A1, A2, A3, A4]; group
    rw [hlhs, hcomm_ba]; group
  -- Now extract `b_aff g h`, `pL_aff g h`, `qL_aff g h` on `U_add`!
  let b_aff (g h : G) : U_add := Additive.ofMul (coord g h 1 1)
  let pFun (g h : G) (a : {u : Q // u ∈ U_norm}) : {u : Q // u ∈ U_norm} :=
    coord g h a 1 * (coord g h 1 1)⁻¹
  let qFun (g h : G) (b : {u : Q // u ∈ U_norm}) : {u : Q // u ∈ U_norm} :=
    coord g h 1 b * (coord g h 1 1)⁻¹
  have hcoord_split : ∀ g h a b, coord g h a b = pFun g h a * qFun g h b * coord g h 1 1 := by
    intro g h a b
    apply Subtype.ext; apply eQ.injective; apply Subtype.ext
    have hab := hD_expand g h a b
    have ha1 := hD_expand g h a 1
    have h1b := hD_expand g h 1 b
    have h11 := hD_expand g h 1 1
    simp only [pFun, qFun, hU_mul_sub, hU_inv_sub]
    have h1_val : (eQ (1 : {u : Q // u ∈ U_norm}).1).1 = 1 := he1_val
    simp only [h1_val, map_one, _root_.inv_one, _root_.mul_one, mul_inv_cancel, _root_.one_mul] at ha1 h1b h11
    rw [hab, ha1, h1b, h11]; group
  have hpFun_mul : ∀ g h a₁ a₂, pFun g h (a₁ * a₂) = pFun g h a₁ * pFun g h a₂ := by
    intro g h a₁ a₂
    apply Subtype.ext; apply eQ.injective; apply Subtype.ext
    have h1_val : (eQ (1 : {u : Q // u ∈ U_norm}).1).1 = 1 := he1_val
    have h12 := hD_expand g h (a₁ * a₂) 1
    have h1 := hD_expand g h a₁ 1
    have h2 := hD_expand g h a₂ 1
    have h0 := hD_expand g h 1 1
    simp only [h1_val, map_one, _root_.inv_one, _root_.mul_one, mul_inv_cancel, _root_.one_mul] at h12 h1 h2 h0
    simp only [pFun, hU_mul_sub, hU_inv_sub]
    rw [h12, h1, h2, h0]
    set A1 := T.ρ (eQ (r (g * h))).1 * (eQ (r g)).1
    set A2 := T.ρ (T.ρ (eQ (r g)).1) * (T.ρ (eQ (r h)).1)⁻¹
    set A3 := (T.ρ (T.ρ (eQ (r h)).1))⁻¹ * T.ρ (eQ (r g)).1
    have hc1 : ∀ x y : D, x ∈ V → y ∈ V → x * y = y * x := fun x y hx hy =>
      congrArg Subtype.val (hV_ab ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hU_mul_sub a₁ a₂, map_mul, map_mul,
        _root_.mul_inv_rev (T.ρ (eQ a₁.1).1) (T.ρ (eQ a₂.1).1),
        _root_.mul_inv_rev (T.ρ (T.ρ (eQ a₁.1).1)) (T.ρ (T.ρ (eQ a₂.1).1))]
    have hsw1 : (T.ρ (eQ a₂.1).1)⁻¹ * (T.ρ (eQ a₁.1).1)⁻¹ = (T.ρ (eQ a₁.1).1)⁻¹ * (T.ρ (eQ a₂.1).1)⁻¹ :=
      hc1 _ _ (V.inv_mem (hVρ _ a₂.2)) (V.inv_mem (hVρ _ a₁.2))
    have hsw2 : (T.ρ (T.ρ (eQ a₂.1).1))⁻¹ * (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ =
        (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (T.ρ (T.ρ (eQ a₂.1).1))⁻¹ :=
      hc1 _ _ (V.inv_mem (hVρ _ (hVρ _ a₂.2))) (V.inv_mem (hVρ _ (hVρ _ a₁.2)))
    rw [hsw1, hsw2]
    have hsw3 : (A1 * (T.ρ (eQ a₂.1).1)⁻¹ * A1⁻¹) *
        ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) =
        ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) *
        (A1 * (T.ρ (eQ a₂.1).1)⁻¹ * A1⁻¹) :=
      hc1 _ _ (hVnorm.conj_mem _ (V.inv_mem (hVρ _ a₂.2)) A1)
        (hVnorm.conj_mem _ (V.inv_mem (hVρ _ (hVρ _ a₁.2))) (A1 * A2 * A3))
    have hsimp1 : A1 * ((T.ρ (eQ a₁.1).1)⁻¹ * (T.ρ (eQ a₂.1).1)⁻¹) * A1⁻¹ =
        (A1 * (T.ρ (eQ a₁.1).1)⁻¹ * A1⁻¹) * (A1 * (T.ρ (eQ a₂.1).1)⁻¹ * A1⁻¹) := by group
    have hsimp2 : (A1 * A2 * A3) * ((T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (T.ρ (T.ρ (eQ a₂.1).1))⁻¹) * (A1 * A2 * A3)⁻¹ =
        ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) *
        ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₂.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) := by group
    rw [hsimp1, hsimp2]
    calc _ = (A1 * (T.ρ (eQ a₁.1).1)⁻¹ * A1⁻¹) *
              ((A1 * (T.ρ (eQ a₂.1).1)⁻¹ * A1⁻¹) *
               ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (A1 * A2 * A3)⁻¹)) *
              ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₂.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) := by group
      _ = (A1 * (T.ρ (eQ a₁.1).1)⁻¹ * A1⁻¹) *
            (((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₁.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) *
             (A1 * (T.ρ (eQ a₂.1).1)⁻¹ * A1⁻¹)) *
            ((A1 * A2 * A3) * (T.ρ (T.ρ (eQ a₂.1).1))⁻¹ * (A1 * A2 * A3)⁻¹) := by rw [hsw3]
      _ = _ := by group
  have hqFun_mul : ∀ g h b₁ b₂, qFun g h (b₁ * b₂) = qFun g h b₁ * qFun g h b₂ := by
    intro g h b₁ b₂
    apply Subtype.ext; apply eQ.injective; apply Subtype.ext
    have h1_val : (eQ (1 : {u : Q // u ∈ U_norm}).1).1 = 1 := he1_val
    have h12 := hD_expand g h 1 (b₁ * b₂)
    have h1 := hD_expand g h 1 b₁
    have h2 := hD_expand g h 1 b₂
    have h0 := hD_expand g h 1 1
    simp only [h1_val, map_one, _root_.inv_one, _root_.mul_one, mul_inv_cancel, _root_.one_mul] at h12 h1 h2 h0
    simp only [qFun, hU_mul_sub, hU_inv_sub]
    rw [h12, h1, h2, h0, hU_mul_sub b₁ b₂]; group
  have hpFun_inj : ∀ g h, Function.Injective (pFun g h) := by
    intro g h a₁ a₂ hEq
    have hc : coord g h a₁ 1 = coord g h a₂ 1 := _root_.mul_right_cancel hEq
    have h1 : (r g * a₁.1) * (r h * (1 : {u : Q // u ∈ U_norm}).1) =
        (r g * a₂.1) * (r h * (1 : {u : Q // u ∈ U_norm}).1) := by
      rw [hcoord_spec, hcoord_spec, hc]
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  have hqFun_inj : ∀ g h, Function.Injective (qFun g h) := by
    intro g h b₁ b₂ hEq
    have hc : coord g h 1 b₁ = coord g h 1 b₂ := _root_.mul_right_cancel hEq
    have h1 : (r g * (1 : {u : Q // u ∈ U_norm}).1) * (r h * b₁.1) =
        (r g * (1 : {u : Q // u ∈ U_norm}).1) * (r h * b₂.1) := by
      rw [hcoord_spec, hcoord_spec, hc]
    exact Subtype.ext (mul_left_cancel (mul_left_cancel h1))
  let pL_aff (g h : G) : U_add ≃ₗ[ZMod p] U_add :=
    let eP := Equiv.ofBijective (fun a : U_add => Additive.ofMul (pFun g h (Additive.toMul a)))
      (Finite.injective_iff_bijective.mp (fun _ _ hEq =>
        Additive.toMul.injective (hpFun_inj g h (Additive.ofMul.injective hEq))))
    { eP with
      map_add' := fun a₁ a₂ => by
        show Additive.ofMul (pFun g h (Additive.toMul a₁ * Additive.toMul a₂)) =
          Additive.ofMul (pFun g h (Additive.toMul a₁) * pFun g h (Additive.toMul a₂))
        rw [hpFun_mul]
      map_smul' := fun c a => by
        have hpow : ∀ k : ℕ, pFun g h (Additive.toMul a ^ k) = (pFun g h (Additive.toMul a)) ^ k := by
          intro k; induction k with
          | zero =>
            show pFun g h 1 = 1
            simp [pFun]
          | succ k ih => rw [pow_succ, hpFun_mul, ih, pow_succ]
        show Additive.ofMul (pFun g h (Additive.toMul a ^ c.val)) =
          Additive.ofMul (pFun g h (Additive.toMul a) ^ c.val)
        rw [hpow] }
  let qL_aff (g h : G) : U_add ≃ₗ[ZMod p] U_add :=
    let eQ' := Equiv.ofBijective (fun b : U_add => Additive.ofMul (qFun g h (Additive.toMul b)))
      (Finite.injective_iff_bijective.mp (fun _ _ hEq =>
        Additive.toMul.injective (hqFun_inj g h (Additive.ofMul.injective hEq))))
    { eQ' with
      map_add' := fun b₁ b₂ => by
        show Additive.ofMul (qFun g h (Additive.toMul b₁ * Additive.toMul b₂)) =
          Additive.ofMul (qFun g h (Additive.toMul b₁) * qFun g h (Additive.toMul b₂))
        rw [hqFun_mul]
      map_smul' := fun c b => by
        have hpow : ∀ k : ℕ, qFun g h (Additive.toMul b ^ k) = (qFun g h (Additive.toMul b)) ^ k := by
          intro k; induction k with
          | zero => show qFun g h 1 = 1; simp [qFun]
          | succ k ih => rw [pow_succ, hqFun_mul, ih, pow_succ]
        show Additive.ofMul (qFun g h (Additive.toMul b ^ c.val)) =
          Additive.ofMul (qFun g h (Additive.toMul b) ^ c.val)
        rw [hpow] }
  let E_aff : AffineExtension Q G p U_add :=
    { e := eAff
      pL := pL_aff
      qL := qL_aff
      b := b_aff
      e_one := heAff_one
      e_mul := fun x y => by
        have hx : x = r (eAff x).1 * (Additive.toMul (eAff x).2).1 := (eAff.symm_apply_apply x).symm
        have hy : y = r (eAff y).1 * (Additive.toMul (eAff y).2).1 := (eAff.symm_apply_apply y).symm
        have hprod : x * y = r ((eAff x).1 * (eAff y).1) *
            (coord (eAff x).1 (eAff y).1 (Additive.toMul (eAff x).2) (Additive.toMul (eAff y).2)).1 := by
          conv_lhs => rw [hx, hy]
          exact hcoord_spec _ _ _ _
        apply eAff.symm.injective
        rw [eAff.symm_apply_apply, hprod]
        change r ((eAff x).1 * (eAff y).1) *
            (coord (eAff x).1 (eAff y).1 (Additive.toMul (eAff x).2) (Additive.toMul (eAff y).2)).1 =
          r ((eAff x).1 * (eAff y).1) *
            (pFun (eAff x).1 (eAff y).1 (Additive.toMul (eAff x).2) *
             qFun (eAff x).1 (eAff y).1 (Additive.toMul (eAff y).2) *
             coord (eAff x).1 (eAff y).1 1 1).1
        rw [← hcoord_split] }
  have hnotnuc : ¬ ∀ w : U_add, E_aff.e.symm (1, w) ∈ Nucleus Q := by
    intro hall
    apply hU_ne
    ext x
    rw [NormalSubloop.mem_bot]
    constructor
    · intro hxU
      have hw := hall (Additive.ofMul ⟨x, hxU⟩)
      have heq : E_aff.e.symm (1, Additive.ofMul ⟨x, hxU⟩) = x := by
        show r 1 * x = x; rw [hr_one, MoufangLoop.one_mul]
      rw [heq, hN1, Set.mem_singleton_iff] at hw
      exact hw
    · rintro rfl; exact U_norm.one_mem
  exact ⟨G, instGrpG, instFinG, p, inferInstance, U_add, instAddCommU, instModU, instFinU, E_aff, hnotnuc⟩

end MoufangAssoc
