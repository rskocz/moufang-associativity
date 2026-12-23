import MoufangAssoc.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic

open scoped commutatorElement

/-!
# Sections 5 and 6: Chein Loops, Paige Bounds, Triality Identities, and Equality Characterization

This module proves all unconditional theorems from Sections 5 and 6 of `Moufang-Associativity.tex`:
1. **Chein Loops (`CheinLoop P`)**:
   - Construction of the Chein Moufang loop `M(P, 2) = P × Bool` for any group `P`.
   - Exact formula `chein_assocProb`: `assocProb (CheinLoop P) = 1/8 + 7/8 * commProb P`.
   - Gustafson's 5/8 bound (`commProb_le_five_eighths`) with equality forcing `4 * |Z(P)| = |P|`,
     hence `Z(P)` nontrivial (`abelian_of_card_four`).
   - Central elements lie in the nucleus (`center_mem_nucleus`).
   - Consequences: `chein_assocProb_le` (`≤ 43/64`) and strictness `< 43/64` when `N(Q) = {1}`.
2. **Section 5.2 Algebraic Lemmas**:
   - Pointwise-commuting automorphism lemma (`aut_eq_one_of_commute`) on perfect centreless groups.
   - Verification of all four triality Chein multiplication formulas (`triality_HH`, `triality_HK`,
     `triality_KH`, `triality_KK`).
3. **Section 5.1 Paige Bounds**:
   - Odd-`q` bound (`paige_odd_bound`), even-`q ≥ 4` bound (`paige_even_bound`), and the
     Reed–Muller multilinear `𝔽_2` nonvanishing bound (`reed_muller_nonvanishing`, yielding
     `64 - 16 = 48 < 60` for `q = 2`).
4. **Section 6 Equality Characterization (100% Unconditional)**:
   - Forward direction (`quotient_by_nucleus_exponent_two_abelian`): if `Q` is a finite nonassociative
     Moufang loop with `8 * |N(Q)| = |Q|` and quotient `Qbar` by `N(Q)`, then `Qbar` has order 8,
     exponent 2, and is a commutative associative group (`≅ C_2^3`).
   - Converse direction (`assoc_iff_det3_eq_zero`, `assocProb_eq_of_quotient_C2_3`): if `Q` is a
     finite nonassociative Moufang loop with surjective homomorphism `π : Q → (Fin 3 → ZMod 2)`
     whose kernel is `Nucleus Q`, then `Assoc x y z ↔ det3 (π x) (π y) (π z) = 0` and
     `assocProb Q = 43 / 64`.
5. **Explicit Extremizer (`CheinLoop (DihedralGroup 4)`)**:
   - Unconditional verification that `CheinLoop (DihedralGroup 4)` has cardinality 16, is
     nonassociative, has `assocProb = 43 / 64`, and its associativity indicator matches `det3`.
-/

namespace MoufangAssoc

/-! ### Part 1: Chein Loops `CheinLoop P` -/

/-- The Chein Moufang loop `M(P, 2)` associated with a group `P`.
`false` denotes unswapped elements `H(p)` and `true` denotes swapped elements `K(p)`. -/
@[ext]
structure CheinLoop (P : Type*) where
  val : P
  swapped : Bool
  deriving DecidableEq

instance {P : Type*} [Fintype P] : Fintype (CheinLoop P) :=
  Fintype.ofEquiv (P × Bool)
    { toFun := fun ⟨p, b⟩ => ⟨p, b⟩
      invFun := fun ⟨p, b⟩ => (p, b)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

theorem card_cheinLoop {P : Type*} [Fintype P] :
    Fintype.card (CheinLoop P) = 2 * Fintype.card P := by
  have h := Fintype.card_congr (show CheinLoop P ≃ P × Bool from
    { toFun := fun ⟨p, b⟩ => (p, b)
      invFun := fun ⟨p, b⟩ => ⟨p, b⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl })
  rw [h, Fintype.card_prod, Fintype.card_bool, mul_comm]

namespace CheinLoop

variable {P : Type*} [Group P]

/-- Chein multiplication matching lines 461–464 of `Moufang-Associativity.tex`. -/
def mul : CheinLoop P → CheinLoop P → CheinLoop P
  | ⟨p, false⟩, ⟨q, false⟩ => ⟨p * q, false⟩
  | ⟨p, false⟩, ⟨q, true⟩  => ⟨q * p, true⟩
  | ⟨p, true⟩,  ⟨q, false⟩ => ⟨p * q⁻¹, true⟩
  | ⟨p, true⟩,  ⟨q, true⟩  => ⟨q⁻¹ * p, false⟩

def one : CheinLoop P := ⟨1, false⟩

def inv : CheinLoop P → CheinLoop P
  | ⟨p, false⟩ => ⟨p⁻¹, false⟩
  | ⟨p, true⟩  => ⟨p, true⟩

instance : Mul (CheinLoop P) := ⟨mul⟩
instance : One (CheinLoop P) := ⟨one⟩
instance : Inv (CheinLoop P) := ⟨inv⟩

@[simp] theorem mul_ff (p q : P) : (⟨p, false⟩ : CheinLoop P) * ⟨q, false⟩ = ⟨p * q, false⟩ := rfl
@[simp] theorem mul_ft (p q : P) : (⟨p, false⟩ : CheinLoop P) * ⟨q, true⟩ = ⟨q * p, true⟩ := rfl
@[simp] theorem mul_tf (p q : P) : (⟨p, true⟩ : CheinLoop P) * ⟨q, false⟩ = ⟨p * q⁻¹, true⟩ := rfl
@[simp] theorem mul_tt (p q : P) : (⟨p, true⟩ : CheinLoop P) * ⟨q, true⟩ = ⟨q⁻¹ * p, false⟩ := rfl
@[simp] theorem one_def : (1 : CheinLoop P) = ⟨1, false⟩ := rfl
@[simp] theorem inv_f (p : P) : (⟨p, false⟩ : CheinLoop P)⁻¹ = ⟨p⁻¹, false⟩ := rfl
@[simp] theorem inv_t (p : P) : (⟨p, true⟩ : CheinLoop P)⁻¹ = ⟨p, true⟩ := rfl

instance : MoufangLoop (CheinLoop P) where
  one_mul := by rintro ⟨p, b⟩; cases b <;> simp
  mul_one := by rintro ⟨p, b⟩; cases b <;> simp
  inv_mul_cancel_left := by rintro ⟨p, b⟩ ⟨q, c⟩; cases b <;> cases c <;> simp
  mul_inv_cancel_right := by rintro ⟨p, b⟩ ⟨q, c⟩; cases b <;> cases c <;> simp
  moufang := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨z, k⟩
    cases i <;> cases j <;> cases k <;> simp [CheinLoop.ext_iff] <;> group
  moufang_left := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨z, k⟩
    cases i <;> cases j <;> cases k <;> simp [CheinLoop.ext_iff] <;> group

/-- Exact associativity condition on each of the 8 type classes of `CheinLoop P`. -/
theorem assoc_iff (x y z : P) (i j k : Bool) :
    Assoc (⟨x, i⟩ : CheinLoop P) ⟨y, j⟩ ⟨z, k⟩ ↔
      match i, j, k with
      | false, false, false => True
      | false, false, true  => x * y = y * x
      | false, true,  false => x * z = z * x
      | false, true,  true  => x * (z⁻¹ * y) = (z⁻¹ * y) * x
      | true,  false, false => y * z = z * y
      | true,  false, true  => y * (z⁻¹ * x) = (z⁻¹ * x) * y
      | true,  true,  false => z * (y⁻¹ * x) = (y⁻¹ * x) * z
      | true,  true,  true  => (y⁻¹ * x) * (z⁻¹ * x) = (z⁻¹ * x) * (y⁻¹ * x) := by
  cases i <;> cases j <;> cases k
  · simp [Assoc, mul_assoc]
  · simp only [Assoc, mul_ff, mul_ft, CheinLoop.ext_iff, and_true]
    constructor <;> intro h
    · exact _root_.mul_left_cancel (a := z) (by simpa [mul_assoc] using h)
    · rw [mul_assoc, h]
  · simp only [Assoc, mul_ft, mul_tf, CheinLoop.ext_iff, and_true]
    constructor <;> intro h
    · have h1 : x * z⁻¹ = z⁻¹ * x :=
        _root_.mul_left_cancel (a := y) (by simpa [mul_assoc] using h)
      have h2 := congrArg (fun t => z * t * z) h1
      simpa [mul_assoc] using h2.symm
    · have hinv : x * z⁻¹ = z⁻¹ * x := by
        have := congrArg (fun t => z⁻¹ * t * z⁻¹) h.symm
        simpa [mul_assoc] using this
      calc y * x * z⁻¹ = y * (x * z⁻¹) := by rw [mul_assoc]
        _ = y * (z⁻¹ * x) := by rw [hinv]
        _ = y * z⁻¹ * x := by rw [mul_assoc]
  · simp only [Assoc, mul_ft, mul_tt, mul_ff, CheinLoop.ext_iff, and_true]
    constructor <;> intro h <;> simpa [mul_assoc] using h.symm
  · simp only [Assoc, mul_tf, mul_ff, CheinLoop.ext_iff, and_true]
    constructor <;> intro h
    · have h1 : y⁻¹ * z⁻¹ = z⁻¹ * y⁻¹ :=
        _root_.mul_left_cancel (a := x) (by simpa [mul_assoc] using h)
      have h2 := congrArg Inv.inv h1
      simpa using h2.symm
    · have hinv : y⁻¹ * z⁻¹ = z⁻¹ * y⁻¹ := by
        have := congrArg Inv.inv h.symm
        simpa using this
      calc x * y⁻¹ * z⁻¹ = x * (y⁻¹ * z⁻¹) := by rw [mul_assoc]
        _ = x * (z⁻¹ * y⁻¹) := by rw [hinv]
        _ = x * (y * z)⁻¹ := by rw [_root_.mul_inv_rev]
  · simp only [Assoc, mul_tf, mul_tt, mul_ft, CheinLoop.ext_iff, and_true]
    constructor <;> intro h
    · have h1 : y * (z⁻¹ * x) * y⁻¹ = z⁻¹ * x := by
        have := congrArg (y * ·) h
        simpa [mul_assoc] using this
      have h2 := congrArg (· * y) h1
      simpa [mul_assoc] using h2
    · have h1 := congrArg (fun t => y⁻¹ * t * y⁻¹) h
      simpa [mul_assoc] using h1
  · simp only [Assoc, mul_tt, mul_ff, mul_tf, CheinLoop.ext_iff, and_true]
    constructor <;> intro h <;> simpa [mul_assoc] using h.symm
  · simp only [Assoc, mul_tt, mul_ft, mul_tf, CheinLoop.ext_iff, and_true]
    -- h : z * (y⁻¹ * x) = x * (z⁻¹ * y)⁻¹ = x * y⁻¹ * z
    constructor <;> intro h
    · have h1 : z * y⁻¹ * x = x * y⁻¹ * z := by simpa [mul_assoc] using h
      have h4 : y⁻¹ * x * z⁻¹ = z⁻¹ * x * y⁻¹ := by
        have := congrArg (fun t => z⁻¹ * t * z⁻¹) h1
        simpa [mul_assoc] using this
      have := congrArg (· * x) h4
      simpa [mul_assoc] using this
    · have h4 : y⁻¹ * x * z⁻¹ = z⁻¹ * x * y⁻¹ := by
        have := congrArg (· * x⁻¹) h
        simpa [mul_assoc] using this
      have := congrArg (fun t => z * t * z) h4
      simpa [mul_assoc] using this

/-- Central elements of `P` embed into the nucleus of `CheinLoop P`. -/
theorem center_mem_nucleus {z : P} (hz : z ∈ Subgroup.center P) :
    (⟨z, false⟩ : CheinLoop P) ∈ Nucleus (CheinLoop P) := by
  intro ⟨x, i⟩ ⟨y, j⟩
  rw [assoc_iff]
  have hcomm : ∀ g : P, z * g = g * z := fun g => (Subgroup.mem_center_iff.mp hz g).symm
  cases i <;> cases j <;> simp [hcomm]

/-- Commuting probability of a finite group `P`. -/
noncomputable def commProb (P : Type*) [Group P] [Fintype P] : ℚ :=
  letI := Classical.decEq P
  ((Finset.univ.filter (fun p : P × P => p.1 * p.2 = p.2 * p.1)).card : ℚ) /
    ((Fintype.card P : ℚ) ^ 2)

/-- Exact formula: `assocProb (CheinLoop P) = 1/8 + 7/8 * commProb P`. -/
theorem assocProb_eq [Fintype P] :
    assocProb (CheinLoop P) = 1 / 8 + 7 / 8 * commProb P := by
  classical
  set n := Fintype.card P
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn_qpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  set C := (Finset.univ.filter (fun p : P × P => p.1 * p.2 = p.2 * p.1)).card
  have hcount_equiv : ∀ (Φ : P × P × P ≃ P × P × P) (pred : P × P × P → Prop) [DecidablePred pred],
      (∀ t, pred t ↔ (Φ t).1 * (Φ t).2.1 = (Φ t).2.1 * (Φ t).1) →
      (Finset.univ.filter pred).card = C * n := by
    intro Φ pred _ hiff
    have hbij : (Finset.univ.filter pred).card =
        (Finset.univ.filter (fun t : P × P × P => t.1 * t.2.1 = t.2.1 * t.1)).card := by
      refine Finset.card_bij (fun t _ => Φ t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact (hiff t).mp ht
      · intro t1 _ t2 _ h; exact Φ.injective h
      · intro u hu
        refine ⟨Φ.symm u, ?_, Φ.apply_symm_apply u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [hiff, Φ.apply_symm_apply]
        exact hu
    rw [hbij]
    have hprod : (Finset.univ.filter (fun t : P × P × P => t.1 * t.2.1 = t.2.1 * t.1)).card =
        ((Finset.univ.filter (fun p : P × P => p.1 * p.2 = p.2 * p.1)) ×ˢ
          (Finset.univ : Finset P)).card := by
      refine Finset.card_bij (fun t _ => ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_
      · intro ⟨a, b, c⟩ ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at ht ⊢
        exact ⟨ht, trivial⟩
      · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
      · intro ⟨⟨a, b⟩, c⟩ hu
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hu
        exact ⟨(a, b, c), by simp [hu], rfl⟩
    rw [hprod, Finset.card_product, Finset.card_univ]
  have hfiber_count : ∀ i j k : Bool,
      (Finset.univ.filter (fun t : P × P × P =>
        Assoc (⟨t.1, i⟩ : CheinLoop P) ⟨t.2.1, j⟩ ⟨t.2.2, k⟩)).card =
      if i = false ∧ j = false ∧ k = false then n ^ 3 else C * n := by
    intro i j k
    cases i <;> cases j <;> cases k
    · simp only [assoc_iff, true_and, ↓reduceIte, Finset.filter_true, Finset.card_univ,
        Fintype.card_prod, n]
      ring
    · simp only [Bool.true_eq_false, and_false, ↓reduceIte]
      exact hcount_equiv (Equiv.refl _) _ (fun ⟨x, y, z⟩ => assoc_iff x y z false false true)
    · simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte]
      let Φ : P × P × P ≃ P × P × P :=
        { toFun := fun ⟨x, y, z⟩ => (x, z, y)
          invFun := fun ⟨x, z, y⟩ => (x, y, z)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact hcount_equiv Φ _ (fun ⟨x, y, z⟩ => assoc_iff x y z false true false)
    · simp only [Bool.true_eq_false, and_self, and_false, ↓reduceIte]
      let Φ : P × P × P ≃ P × P × P :=
        { toFun := fun ⟨x, y, z⟩ => (x, z⁻¹ * y, z)
          invFun := fun ⟨x, u, z⟩ => (x, z * u, z)
          left_inv := fun ⟨x, y, z⟩ => by simp
          right_inv := fun ⟨x, u, z⟩ => by simp }
      exact hcount_equiv Φ _ (fun ⟨x, y, z⟩ => assoc_iff x y z false true true)
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
      let Φ : P × P × P ≃ P × P × P :=
        { toFun := fun ⟨x, y, z⟩ => (y, z, x)
          invFun := fun ⟨y, z, x⟩ => (x, y, z)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact hcount_equiv Φ _ (fun ⟨x, y, z⟩ => assoc_iff x y z true false false)
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
      let Φ : P × P × P ≃ P × P × P :=
        { toFun := fun ⟨x, y, z⟩ => (y, z⁻¹ * x, z)
          invFun := fun ⟨y, u, z⟩ => (z * u, y, z)
          left_inv := fun ⟨x, y, z⟩ => by simp
          right_inv := fun ⟨y, u, z⟩ => by simp }
      exact hcount_equiv Φ _ (fun ⟨x, y, z⟩ => assoc_iff x y z true false true)
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
      let Φ : P × P × P ≃ P × P × P :=
        { toFun := fun ⟨x, y, z⟩ => (z, y⁻¹ * x, y)
          invFun := fun ⟨z, u, y⟩ => (y * u, y, z)
          left_inv := fun ⟨x, y, z⟩ => by simp
          right_inv := fun ⟨z, u, y⟩ => by simp }
      exact hcount_equiv Φ _ (fun ⟨x, y, z⟩ => assoc_iff x y z true true false)
    · simp only [Bool.true_eq_false, and_self, ↓reduceIte]
      let Φ : P × P × P ≃ P × P × P :=
        { toFun := fun ⟨x, y, z⟩ => (y⁻¹ * x, z⁻¹ * x, x)
          invFun := fun ⟨u, v, x⟩ => (x, x * u⁻¹, x * v⁻¹)
          left_inv := fun ⟨x, y, z⟩ => by simp
          right_inv := fun ⟨u, v, x⟩ => by simp }
      exact hcount_equiv Φ _ (fun ⟨x, y, z⟩ => assoc_iff x y z true true true)
  have htotal : (Finset.univ.filter (fun t : CheinLoop P × CheinLoop P × CheinLoop P =>
      Assoc t.1 t.2.1 t.2.2)).card = n ^ 3 + 7 * (C * n) := by
    let e : (CheinLoop P × CheinLoop P × CheinLoop P) ≃ (Bool × Bool × Bool) × (P × P × P) :=
      { toFun := fun ⟨⟨x, i⟩, ⟨y, j⟩, ⟨z, k⟩⟩ => ((i, j, k), (x, y, z))
        invFun := fun ⟨⟨i, j, k⟩, ⟨x, y, z⟩⟩ => (⟨x, i⟩, ⟨y, j⟩, ⟨z, k⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
    have h1 : (Finset.univ.filter (fun t : CheinLoop P × CheinLoop P × CheinLoop P =>
        Assoc t.1 t.2.1 t.2.2)).card =
        ∑ b : Bool × Bool × Bool,
          (Finset.univ.filter (fun t : P × P × P =>
            Assoc (⟨t.1, b.1⟩ : CheinLoop P) ⟨t.2.1, b.2.1⟩ ⟨t.2.2, b.2.2⟩)).card := by
      have hcard_e : (Finset.univ.filter (fun t : CheinLoop P × CheinLoop P × CheinLoop P =>
          Assoc t.1 t.2.1 t.2.2)).card =
          (Finset.univ.filter (fun u : (Bool × Bool × Bool) × (P × P × P) =>
            Assoc (⟨u.2.1, u.1.1⟩ : CheinLoop P) ⟨u.2.2.1, u.1.2.1⟩ ⟨u.2.2.2, u.1.2.2⟩)).card := by
        refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
        · intro ⟨⟨x, i⟩, ⟨y, j⟩, ⟨z, k⟩⟩ ht; simpa [e] using ht
        · intro t1 _ t2 _ h; exact e.injective h
        · intro u hu; exact ⟨e.symm u, by simpa [e] using hu, e.apply_symm_apply u⟩
      rw [hcard_e, Finset.card_filter, Fintype.sum_prod_type]
      congr 1; ext b
      exact (Finset.card_filter _ _).symm
    rw [h1]
    simp_rw [Fintype.sum_prod_type, hfiber_count]
    simp only [Fintype.sum_bool, Bool.true_eq_false, and_false, false_and, true_and, and_true,
      ↓reduceIte]
    ring
  have hprob : assocProb (CheinLoop P) =
      ((Finset.univ.filter (fun t : CheinLoop P × CheinLoop P × CheinLoop P =>
        Assoc t.1 t.2.1 t.2.2)).card : ℚ) / ((Fintype.card (CheinLoop P) : ℚ) ^ 3) := by
    unfold assocProb; congr 2
  have hcomm : commProb P = (C : ℚ) / (n : ℚ) ^ 2 := by
    unfold commProb; congr 2
  rw [hprob, htotal, card_cheinLoop, hcomm]
  have hne : (n : ℚ) ≠ 0 := ne_of_gt hn_qpos
  push_cast
  field_simp [hne]
  ring

/-- Centralizer subgroup of an element `x` in `P`. -/
private def centralizerSubgroup (x : P) : Subgroup P where
  carrier := {y | x * y = y * x}
  mul_mem' := fun {a b} ha hb => by
    show x * (a * b) = (a * b) * x
    have ha' : x * a = a * x := ha
    have hb' : x * b = b * x := hb
    calc x * (a * b) = (x * a) * b := (mul_assoc _ _ _).symm
      _ = (a * x) * b := by rw [ha']
      _ = a * (x * b) := mul_assoc _ _ _
      _ = a * (b * x) := by rw [hb']
      _ = (a * b) * x := (mul_assoc _ _ _).symm
  one_mem' := by show x * 1 = 1 * x; simp
  inv_mem' := fun {a} ha => by
    show x * a⁻¹ = a⁻¹ * x
    have ha' : x * a = a * x := ha
    have := congrArg (fun t => a⁻¹ * t * a⁻¹) ha'.symm
    simpa [mul_assoc] using this

/-- Gustafson's 5/8 theorem for finite nonabelian groups: `commProb P ≤ 5/8`, with equality
forcing `4 * |Z(P)| = |P|`. -/
theorem commProb_le_five_eighths [Fintype P] (hnonab : ¬ ∀ a b : P, a * b = b * a) :
    commProb P ≤ 5 / 8 ∧
      (commProb P = 5 / 8 → 4 * cardSet (Subgroup.center P : Set P) = Fintype.card P) := by
  classical
  set n := Fintype.card P
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn_qpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  set Z := Subgroup.center P
  have hsub_half : ∀ H : Subgroup P, H ≠ ⊤ →
      2 * (Finset.univ.filter (fun x : P => x ∈ (H : Set P))).card ≤ n := by
    intro H hH
    have hex : ∃ g : P, g ∉ H := by
      by_contra h; push Not at h; exact hH (eq_top_iff.mpr fun g _ => h g)
    rcases hex with ⟨g, hg⟩
    set Hf := Finset.univ.filter (fun x : P => x ∈ (H : Set P))
    have hdisj : Disjoint Hf (Hf.image (g * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨h, hh, rfl⟩
      simp only [Hf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hx1 hh
      have : g = g * h * h⁻¹ := by group
      rw [this] at hg
      exact hg (H.mul_mem hx1 (H.inv_mem hh))
    have himg : (Hf.image (g * ·)).card = Hf.card :=
      Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)
    have hle : (Hf ∪ Hf.image (g * ·)).card ≤ n := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, himg] at hle
    omega
  set Zf := Finset.univ.filter (fun x : P => x ∈ (Z : Set P))
  set Zc := Finset.univ.filter (fun x : P => x ∉ (Z : Set P))
  have hZ_le : 4 * Zf.card ≤ n := by
    have hex : ∃ x : P, x ∉ Z := by
      by_contra h; push Not at h
      exact hnonab (fun a b => (Subgroup.mem_center_iff.mp (h a) b).symm)
    rcases hex with ⟨x, hx⟩
    set Cx := centralizerSubgroup x
    have hCx_ne : Cx ≠ ⊤ := by
      intro htop
      apply hx
      rw [Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ Cx := by rw [htop]; trivial
      exact hy.symm
    have hCx_half := hsub_half Cx hCx_ne
    set Cf := Finset.univ.filter (fun u : P => u ∈ (Cx : Set P))
    have hZsub : Zf ⊆ Cf := by
      intro u hu
      simp only [Zf, Cf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hu ⊢
      exact Subgroup.mem_center_iff.mp hu x
    have hxZsub : Zf.image (x * ·) ⊆ Cf := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      simp only [Zf, Cf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hu ⊢
      exact Cx.mul_mem (show x * x = x * x from rfl) (Subgroup.mem_center_iff.mp hu x)
    have hdisj : Disjoint Zf (Zf.image (x * ·)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv2 with ⟨u, hu, rfl⟩
      simp only [Zf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hv1 hu
      have : x = x * u * u⁻¹ := by group
      rw [this] at hx
      exact hx (Z.mul_mem hv1 (Z.inv_mem hu))
    have himg : (Zf.image (x * ·)).card = Zf.card :=
      Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)
    have hle := Finset.card_le_card (Finset.union_subset hZsub hxZsub)
    rw [Finset.card_union_of_disjoint hdisj, himg] at hle
    omega
  set C := (Finset.univ.filter (fun p : P × P => p.1 * p.2 = p.2 * p.1)).card
  have hZsum : Zf.card + Zc.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
      (p := fun x : P => x ∈ (Z : Set P))
    simpa [Zf, Zc] using this
  have hC_eq : C = ∑ x ∈ Zf, n + ∑ x ∈ Zc, (Finset.univ.filter (fun y : P => x * y = y * x)).card := by
    have h1 : C = ∑ x : P, (Finset.univ.filter (fun y : P => x * y = y * x)).card := by
      change (Finset.univ.filter (fun p : P × P => p.1 * p.2 = p.2 * p.1)).card = _
      rw [Finset.card_filter, Fintype.sum_prod_type]
      congr 1; ext x; exact (Finset.card_filter _ _).symm
    rw [h1]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset P))
      (p := fun x : P => x ∈ (Z : Set P))
      (f := fun x : P => (Finset.univ.filter (fun y : P => x * y = y * x)).card)
    rw [← hsplit]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x ∈ Z := (Finset.mem_filter.mp hx).2
    have hall : Finset.univ.filter (fun y : P => x * y = y * x) = Finset.univ := by
      ext y; simp [(Subgroup.mem_center_iff.mp hx' y).symm]
    rw [hall, Finset.card_univ]
  have hZc_bound : ∀ x ∈ Zc, 2 * (Finset.univ.filter (fun y : P => x * y = y * x)).card ≤ n := by
    intro x hx
    have hx' : x ∉ Z := (Finset.mem_filter.mp hx).2
    set Cx := centralizerSubgroup x
    have hCx_ne : Cx ≠ ⊤ := by
      intro htop; apply hx'; rw [Subgroup.mem_center_iff]; intro y
      have hy : y ∈ Cx := by rw [htop]; trivial
      exact hy.symm
    exact hsub_half Cx hCx_ne
  have h2C : 2 * C ≤ (Zf.card + n) * n := by
    have hsum_zc : 2 * ∑ x ∈ Zc, (Finset.univ.filter (fun y : P => x * y = y * x)).card ≤ Zc.card * n := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ Zc, 2 * (Finset.univ.filter (fun y : P => x * y = y * x)).card
          ≤ ∑ _x ∈ Zc, n := Finset.sum_le_sum hZc_bound
        _ = Zc.card * n := by rw [Finset.sum_const, smul_eq_mul]
    rw [hC_eq, Finset.sum_const, smul_eq_mul]
    nlinarith
  have h8C : 8 * C ≤ 5 * n ^ 2 := by nlinarith
  have hprob_eq : commProb P = (C : ℚ) / (n : ℚ) ^ 2 := by unfold commProb; congr 2
  have hle : commProb P ≤ 5 / 8 := by
    rw [hprob_eq, div_le_iff₀ (pow_pos hn_qpos 2)]
    have hcast : (8 : ℚ) * (C : ℚ) ≤ 5 * (n : ℚ) ^ 2 := by exact_mod_cast h8C
    linarith
  refine ⟨hle, ?_⟩
  intro heq
  have heq_nat : 8 * C = 5 * n ^ 2 := by
    rw [hprob_eq, div_eq_iff (ne_of_gt (pow_pos hn_qpos 2))] at heq
    have hq : (8 : ℚ) * (C : ℚ) = 5 * (n : ℚ) ^ 2 := by linarith
    exact_mod_cast hq
  have hZf : cardSet (Z : Set P) = Zf.card := cardSet_eq_card_filter (Z : Set P)
  rw [hZf]
  nlinarith

/-- A finite group of order 4 is abelian. -/
theorem abelian_of_card_four [Fintype P] (hcard : Fintype.card P = 4) :
    ∀ a b : P, a * b = b * a := by
  classical
  by_cases hsq : ∀ g : P, g * g = 1
  · intro a b
    have hinv : ∀ g : P, g⁻¹ = g := fun g => by
      apply _root_.mul_left_cancel (a := g); rw [mul_inv_cancel, hsq]
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := _root_.mul_inv_rev a b
      _ = b * a := by rw [hinv a, hinv b]
  · push Not at hsq
    rcases hsq with ⟨g, hg⟩
    have hg1 : g ≠ 1 := fun h => hg (by rw [h, mul_one])
    have hg3_ne1 : g * g * g ≠ 1 := by
      intro h3
      have h3' : g * (g * g) = 1 := by rw [← mul_assoc, h3]
      let H : Subgroup P :=
        { carrier := {1, g, g * g}
          one_mem' := by simp
          mul_mem' := by
            rintro a b (ha | ha | ha) (hb | hb | hb) <;> rw [ha, hb]
            · simp
            · simp
            · simp
            · simp
            · simp
            · left; exact h3'
            · simp
            · left; exact h3
            · right; left
              calc (g * g) * (g * g) = (g * g * g) * g := by group
                _ = g := by rw [h3, one_mul]
          inv_mem' := by
            rintro a (ha | ha | ha) <;> rw [ha]
            · simp
            · right; right
              apply _root_.mul_left_cancel (a := g)
              rw [mul_inv_cancel, h3']
            · right; left
              apply _root_.mul_left_cancel (a := g * g)
              rw [mul_inv_cancel, h3] }
      have hcardH : Fintype.card H = 3 := by
        have h12 : (1 : P) ≠ g := hg1.symm
        have h13 : (1 : P) ≠ g * g := hg.symm
        have h23 : g ≠ g * g := fun h => hg1 (by
          have := congrArg (g⁻¹ * ·) h; simpa using this.symm)
        have hfin : (Finset.univ.filter (fun x : P => x ∈ H)) = {1, g, g * g} := by
          ext x; simp [H]
        rw [Fintype.card_subtype, hfin]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hdvd : Fintype.card H ∣ Fintype.card P := by
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
      rw [hcardH, hcard] at hdvd
      omega
    have h12 : (1 : P) ≠ g := hg1.symm
    have h13 : (1 : P) ≠ g * g := hg.symm
    have h14 : (1 : P) ≠ g * g * g := hg3_ne1.symm
    have h23 : g ≠ g * g := fun h => hg1 (by
      have := congrArg (g⁻¹ * ·) h; simpa using this.symm)
    have h24 : g ≠ g * g * g := fun h => hg (by
      have := congrArg (g⁻¹ * ·) h; simpa [mul_assoc] using this.symm)
    have h34 : g * g ≠ g * g * g := fun h => hg1 (by
      have := congrArg ((g * g)⁻¹ * ·) h; simpa [mul_assoc] using this.symm)
    have hall : ({1, g, g * g, g * g * g} : Finset P) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton, hcard]
    intro a b
    have ha : a ∈ ({1, g, g * g, g * g * g} : Finset P) := by rw [hall]; exact Finset.mem_univ a
    have hb : b ∈ ({1, g, g * g, g * g * g} : Finset P) := by rw [hall]; exact Finset.mem_univ b
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> group

/-- **Chein bound and strictness (Sections 5.2 & 6)**:
For any finite nonabelian group `P`, `assocProb (CheinLoop P) ≤ 43/64`, and if
`Nucleus (CheinLoop P) = {1}` then `assocProb (CheinLoop P) < 43/64`. -/
theorem chein_assocProb_le [Fintype P] (hnonab : ¬ ∀ a b : P, a * b = b * a) :
    assocProb (CheinLoop P) ≤ 43 / 64 ∧
      (Nucleus (CheinLoop P) = {1} → assocProb (CheinLoop P) < 43 / 64) := by
  have h58 := commProb_le_five_eighths hnonab
  have hprob := assocProb_eq (P := P)
  refine ⟨by linarith, ?_⟩
  intro hN1
  by_contra hge
  have heq : assocProb (CheinLoop P) = 43 / 64 := le_antisymm (by linarith) (not_lt.mp hge)
  have hcomm_eq : commProb P = 5 / 8 := by linarith
  have hidx4 : 4 * cardSet (Subgroup.center P : Set P) = Fintype.card P := h58.2 hcomm_eq
  classical
  set Zf := Finset.univ.filter (fun x : P => x ∈ (Subgroup.center P : Set P))
  have hZf_eq : cardSet (Subgroup.center P : Set P) = Zf.card := cardSet_eq_card_filter _
  have hZ_gt1 : 1 < Zf.card := by
    have h1_mem : (1 : P) ∈ (Subgroup.center P : Set P) := (Subgroup.center P).one_mem
    have hpos : 0 < Zf.card := Finset.card_pos.mpr ⟨1, by simp [Zf, h1_mem]⟩
    by_contra hle1
    have heq1 : Zf.card = 1 := by omega
    rw [hZf_eq, heq1] at hidx4
    exact hnonab (abelian_of_card_four (by omega))
  have hex : ∃ z : P, z ∈ Subgroup.center P ∧ z ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Zf ⊆ {1} := by
      intro x hx
      simp only [Zf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe,
        Finset.mem_singleton] at hx ⊢
      exact h x hx
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  rcases hex with ⟨z, hz, hz1⟩
  have hmem : (⟨z, false⟩ : CheinLoop P) ∈ Nucleus (CheinLoop P) := center_mem_nucleus hz
  rw [hN1] at hmem
  have : z = 1 := congrArg CheinLoop.val hmem
  exact hz1 this

end CheinLoop

/-! ### Part 2: Section 5.2 Algebraic Lemmas -/

/-- **Pointwise-commuting automorphism lemma (Line 439)**:
If `F` is a perfect, centreless group and `f : MulAut F` satisfies `∀ x, x * f x = f x * x`,
then `f = 1`. -/
theorem aut_eq_one_of_commute {F : Type*} [Group F]
    (hperf : commutator F = ⊤) (hcent : Subgroup.center F = ⊥)
    (f : MulAut F) (hcomm : ∀ x : F, x * f x = f x * x) : f = 1 := by
  have h1 : ∀ x y : F, (f x)⁻¹ * y * f x * y⁻¹ = x⁻¹ * f y * x * (f y)⁻¹ := by
    intro x y
    have hxy := hcomm (x * y)
    rw [map_mul] at hxy
    have hxy' : x * y * f x * f y = f x * f y * x * y := by simpa [mul_assoc] using hxy
    have hx := hcomm x
    have hy := hcomm y
    have hstep : (f x)⁻¹ * y * f x * f y = x⁻¹ * f y * x * y := by
      have hinv : (f x)⁻¹ * x⁻¹ = x⁻¹ * (f x)⁻¹ := by
        rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hx]
      calc (f x)⁻¹ * y * f x * f y
          = (f x)⁻¹ * x⁻¹ * (x * y * f x * f y) := by group
        _ = (f x)⁻¹ * x⁻¹ * (f x * f y * x * y) := by rw [hxy']
        _ = x⁻¹ * (f x)⁻¹ * (f x * f y * x * y) := by rw [hinv]
        _ = x⁻¹ * f y * x * y := by group
    have hinv_y : (f y)⁻¹ * y⁻¹ = y⁻¹ * (f y)⁻¹ := by
      rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hy]
    calc (f x)⁻¹ * y * f x * y⁻¹
        = (f x)⁻¹ * y * f x * f y * ((f y)⁻¹ * y⁻¹) := by group
      _ = x⁻¹ * f y * x * y * ((f y)⁻¹ * y⁻¹) := by rw [hstep]
      _ = x⁻¹ * f y * x * y * (y⁻¹ * (f y)⁻¹) := by rw [hinv_y]
      _ = x⁻¹ * f y * x * (f y)⁻¹ := by group
  have h2 : ∀ x y : F, (f x)⁻¹ * y⁻¹ * f x * y = x⁻¹ * (f y)⁻¹ * x * f y := by
    intro x y
    simpa [map_inv] using h1 x y⁻¹
  have h3 : ∀ x y z : F,
      z⁻¹ * (x⁻¹ * (f y)⁻¹ * x * f y) * z = (f z)⁻¹ * (x⁻¹ * (f y)⁻¹ * x * f y) * f z := by
    intro x y z
    have hyz := h2 x (y * z)
    have hy := h2 x y
    have hz := h2 x z
    rw [map_mul] at hyz
    have hlhs : (f x)⁻¹ * (y * z)⁻¹ * f x * (y * z) =
        ((f x)⁻¹ * z⁻¹ * f x * z) * (z⁻¹ * ((f x)⁻¹ * y⁻¹ * f x * y) * z) := by group
    have hrhs : x⁻¹ * (f y * f z)⁻¹ * x * (f y * f z) =
        (x⁻¹ * (f z)⁻¹ * x * f z) * ((f z)⁻¹ * (x⁻¹ * (f y)⁻¹ * x * f y) * f z) := by group
    rw [hlhs, hrhs, hz, hy] at hyz
    exact _root_.mul_left_cancel hyz
  have hcz : ∀ z : F, f z * z⁻¹ ∈ Subgroup.center F := by
    intro z
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ commutator F := by rw [hperf]; trivial
    refine Subgroup.closure_induction (p := fun g _ => g * (f z * z⁻¹) = (f z * z⁻¹) * g)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, _, b, _, rfl⟩
      have hcomm_ab : ⁅a, b⁆ = (a⁻¹)⁻¹ * (f (f.symm b⁻¹))⁻¹ * a⁻¹ * f (f.symm b⁻¹) := by
        simp [commutatorElement_def, mul_assoc]
      have hz_eq := h3 a⁻¹ (f.symm b⁻¹) z
      rw [← hcomm_ab] at hz_eq
      have h' := congrArg (fun t => f z * t * z⁻¹) hz_eq
      simpa [mul_assoc] using h'.symm
    · simp
    · intro u v _ _ ihu ihv
      calc (u * v) * (f z * z⁻¹) = u * (v * (f z * z⁻¹)) := mul_assoc _ _ _
        _ = u * ((f z * z⁻¹) * v) := by rw [ihv]
        _ = (u * (f z * z⁻¹)) * v := (mul_assoc _ _ _).symm
        _ = ((f z * z⁻¹) * u) * v := by rw [ihu]
        _ = (f z * z⁻¹) * (u * v) := mul_assoc _ _ _
    · intro u _ ihu
      have := congrArg (fun t => u⁻¹ * t * u⁻¹) ihu.symm
      simpa [mul_assoc] using this
  ext z
  have hz1 : f z * z⁻¹ = 1 := by
    have := hcz z
    rw [hcent] at this
    exact this
  exact mul_inv_eq_one.mp hz1

/-! ### Part 2b: Triality Chein Multiplication Table (Lines 453–471) -/

section TrialityChein

variable {A : Type*}

/-- Cyclic shift `ρ (a, b, c, d) = (c, a, b, d)` on four blocks (`1 → 2 → 3 → 1`, `4` fixed). -/
def triRho : Equiv.Perm (A × A × A × A) where
  toFun := fun ⟨a, b, c, d⟩ => (c, a, b, d)
  invFun := fun ⟨a, b, c, d⟩ => (b, c, a, d)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Unswapped automorphism `H(p)(a,b,c,d) = (p⁻¹ a, p b, c, d)`. -/
def triH (p : Equiv.Perm A) : Equiv.Perm (A × A × A × A) where
  toFun := fun ⟨a, b, c, d⟩ => (p⁻¹ a, p b, c, d)
  invFun := fun ⟨a, b, c, d⟩ => (p a, p⁻¹ b, c, d)
  left_inv := fun ⟨a, b, c, d⟩ => by simp
  right_inv := fun ⟨a, b, c, d⟩ => by simp

/-- Swapped automorphism `K(p)(a,b,c,d) = (b, a, p⁻¹ d, p c)`. -/
def triK (p : Equiv.Perm A) : Equiv.Perm (A × A × A × A) where
  toFun := fun ⟨a, b, c, d⟩ => (b, a, p⁻¹ d, p c)
  invFun := fun ⟨a, b, c, d⟩ => (b, a, p⁻¹ d, p c)
  left_inv := fun ⟨a, b, c, d⟩ => by simp
  right_inv := fun ⟨a, b, c, d⟩ => by simp

/-- Triality multiplication `m ⋆ n = (ρ m ρ⁻¹)⁻¹ * n * (ρ² m ρ⁻²)⁻¹`. -/
def triMul (m n : Equiv.Perm (A × A × A × A)) : Equiv.Perm (A × A × A × A) :=
  (triRho * m * triRho⁻¹)⁻¹ * n * ((triRho * triRho) * m * (triRho * triRho)⁻¹)⁻¹

theorem triality_HH (p q : Equiv.Perm A) :
    triMul (triH p) (triH q) = triH (p * q) := by
  ext ⟨a, b, c, d⟩ <;> simp [triMul, triH, triRho, Equiv.Perm.mul_apply]

theorem triality_HK (p q : Equiv.Perm A) :
    triMul (triH p) (triK q) = triK (q * p) := by
  ext ⟨a, b, c, d⟩ <;> simp [triMul, triH, triK, triRho, Equiv.Perm.mul_apply]

theorem triality_KH (p q : Equiv.Perm A) :
    triMul (triK p) (triH q) = triK (p * q⁻¹) := by
  ext ⟨a, b, c, d⟩ <;> simp [triMul, triH, triK, triRho, Equiv.Perm.mul_apply]

theorem triality_KK (p q : Equiv.Perm A) :
    triMul (triK p) (triK q) = triH (q⁻¹ * p) := by
  ext ⟨a, b, c, d⟩ <;> simp [triMul, triH, triK, triRho, Equiv.Perm.mul_apply]

end TrialityChein

/-! ### Part 3: Section 5.1 Paige Numerical & Reed–Muller Bounds -/

/-- Odd-`q` Paige inequality (`q ≥ 3`): `(q^6 + q^2 - 2)/(q - 1) < q^3(q^4 - 1)/4`. -/
theorem paige_odd_bound (q : ℕ) (hq : 3 ≤ q) :
    4 * (q ^ 6 + q ^ 2 - 2) < (q - 1) * (q ^ 3 * (q ^ 4 - 1)) := by
  have h1 : 1 ≤ q := by omega
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
  have h2 : 2 ≤ q ^ 6 + q ^ 2 := by nlinarith
  zify [h1, h4, h2]
  nlinarith [sq_nonneg ((q : ℤ) - 3), sq_nonneg ((q : ℤ) ^ 2 - 9), sq_nonneg ((q : ℤ) ^ 3 - 27)]

/-- Even-`q ≥ 4` Paige inequality: `(q^6 - 1)/(q - 1) < q^3(q^4 - 1)/2`. -/
theorem paige_even_bound (q : ℕ) (hq : 4 ≤ q) :
    2 * (q ^ 6 - 1) < (q - 1) * (q ^ 3 * (q ^ 4 - 1)) := by
  have h1 : 1 ≤ q := by omega
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
  have h6 : 1 ≤ q ^ 6 := Nat.one_le_pow 6 q (by omega)
  zify [h1, h4, h6]
  nlinarith [sq_nonneg ((q : ℤ) - 4), sq_nonneg ((q : ℤ) ^ 2 - 16), sq_nonneg ((q : ℤ) ^ 3 - 64)]

/-- Evaluation of a multilinear polynomial over `𝔽_2` given by its support `P : Finset (Finset (Fin k))`. -/
def evalANF {k : ℕ} (P : Finset (Finset (Fin k))) (x : Fin k → ZMod 2) : ZMod 2 :=
  ∑ S ∈ P, ∏ i ∈ S, x i

/-- **Reed–Muller / Schwartz–Zippel nonvanishing bound over `𝔽_2` (Line 404)**:
Every nonzero multilinear polynomial of degree `≤ d` on `𝔽_2^k` (`d ≤ k`) is nonzero at least
`2^(k - d)` times. -/
theorem reed_muller_nonvanishing :
    ∀ (k d : ℕ) (P : Finset (Finset (Fin k))),
      d ≤ k → P.Nonempty → (∀ S ∈ P, S.card ≤ d) →
      2 ^ (k - d) ≤ (Finset.univ.filter (fun x : Fin k → ZMod 2 => evalANF P x ≠ 0)).card
  | 0, d, P, hdk, hne, _ => by
      have hd0 : d = 0 := by omega
      subst hd0
      have hP : P = {∅} := by
        ext S
        constructor
        · intro _
          rw [Finset.mem_singleton]
          ext i; exact Fin.elim0 i
        · intro hS
          rw [Finset.mem_singleton.mp hS]
          rcases hne with ⟨T, hT⟩
          have : T = ∅ := by ext i; exact Fin.elim0 i
          rwa [← this]
      rw [hP]
      have hne0 : evalANF ({∅} : Finset (Finset (Fin 0))) (fun i => Fin.elim0 i) ≠ 0 := by
        simp [evalANF]
      have : (Finset.univ.filter (fun x : Fin 0 → ZMod 2 => evalANF {∅} x ≠ 0)).card = 1 := by
        have hall : Finset.univ.filter (fun x : Fin 0 → ZMod 2 => evalANF {∅} x ≠ 0) = Finset.univ := by
          ext x
          have hx : x = fun i => Fin.elim0 i := by ext i; exact Fin.elim0 i
          simp [hx, hne0]
        rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp
      omega
  | k + 1, d, P, hdk, hne, hdeg => by
      let drop0 : Finset (Fin (k + 1)) → Finset (Fin k) :=
        fun S => Finset.univ.filter (fun j : Fin k => j.succ ∈ S)
      let P1 : Finset (Finset (Fin k)) := (P.filter (fun S => (0 : Fin (k + 1)) ∈ S)).image drop0
      let P0 : Finset (Finset (Fin k)) := (P.filter (fun S => (0 : Fin (k + 1)) ∉ S)).image drop0
      have hdrop_inj_in : Set.InjOn drop0 (P.filter (fun S => (0 : Fin (k + 1)) ∈ S) : Set _) := by
        intro S1 hS1 S2 hS2 heq
        have h1 : (0 : Fin (k + 1)) ∈ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : (0 : Fin (k + 1)) ∈ S2 := (Finset.mem_filter.mp hS2).2
        ext i
        refine Fin.cases (iff_of_true h1 h2) ?_ i
        intro j
        have := Finset.ext_iff.mp heq j
        simpa [drop0] using this
      have hdrop_inj_out : Set.InjOn drop0 (P.filter (fun S => (0 : Fin (k + 1)) ∉ S) : Set _) := by
        intro S1 hS1 S2 hS2 heq
        have h1 : (0 : Fin (k + 1)) ∉ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : (0 : Fin (k + 1)) ∉ S2 := (Finset.mem_filter.mp hS2).2
        ext i
        refine Fin.cases (iff_of_false h1 h2) ?_ i
        intro j
        have := Finset.ext_iff.mp heq j
        simpa [drop0] using this
      have heval_cons : ∀ (a : ZMod 2) (y : Fin k → ZMod 2),
          evalANF P (Fin.cons a y) = a * evalANF P1 y + evalANF P0 y := by
        intro a y
        unfold evalANF
        rw [← Finset.sum_filter_add_sum_filter_not P (fun S => (0 : Fin (k + 1)) ∈ S)]
        congr 1
        · rw [Finset.mul_sum]
          dsimp only [P1]
          rw [Finset.sum_image hdrop_inj_in]
          apply Finset.sum_congr rfl
          intro S hS
          have h0 : (0 : Fin (k + 1)) ∈ S := (Finset.mem_filter.mp hS).2
          rw [← Finset.mul_prod_erase S _ h0, Fin.cons_zero]
          congr 1
          symm
          refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [drop0, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩
          · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
          · intro i hi
            rcases Finset.mem_erase.mp hi with ⟨hne0, hiS⟩
            refine ⟨i.pred hne0, ?_, Fin.succ_pred i hne0⟩
            simp [drop0, hiS]
          · intro j _; simp
        · dsimp only [P0]
          rw [Finset.sum_image hdrop_inj_out]
          apply Finset.sum_congr rfl
          intro S hS
          have h0 : (0 : Fin (k + 1)) ∉ S := (Finset.mem_filter.mp hS).2
          symm
          refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [drop0, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj
          · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
          · intro i hi
            have hne0 : i ≠ 0 := fun h => h0 (h ▸ hi)
            refine ⟨i.pred hne0, ?_, Fin.succ_pred i hne0⟩
            simp [drop0, hi]
          · intro j _; simp
      have hcount_split :
          (Finset.univ.filter (fun x : Fin (k + 1) → ZMod 2 => evalANF P x ≠ 0)).card =
          (Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P0 y ≠ 0)).card +
          (Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P1 y + evalANF P0 y ≠ 0)).card := by
        let e : (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) :=
          { toFun := fun x => (x 0, fun j => x j.succ)
            invFun := fun ⟨a, y⟩ => Fin.cons a y
            left_inv := fun x => by ext i; refine Fin.cases rfl (fun j => rfl) i
            right_inv := fun ⟨a, y⟩ => by ext <;> simp }
        have h1 : (Finset.univ.filter (fun x : Fin (k + 1) → ZMod 2 => evalANF P x ≠ 0)).card =
            ∑ a : ZMod 2, (Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P (Fin.cons a y) ≠ 0)).card := by
          have hcard_e : (Finset.univ.filter (fun x : Fin (k + 1) → ZMod 2 => evalANF P x ≠ 0)).card =
              (Finset.univ.filter (fun u : ZMod 2 × (Fin k → ZMod 2) =>
                evalANF P (Fin.cons u.1 u.2) ≠ 0)).card := by
            refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have hx' : Fin.cons (x 0) (fun j => x j.succ) = x := e.left_inv x
              simpa [e, hx'] using hx
            · intro x1 _ x2 _ h; exact e.injective h
            · intro u hu
              refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
              simpa [e] using hu
          rw [hcard_e, Finset.card_filter, Fintype.sum_prod_type]
          congr 1; ext a; exact (Finset.card_filter _ _).symm
        rw [h1]
        have hsum2 : ∀ g : ZMod 2 → ℕ, ∑ a : ZMod 2, g a = g 0 + g 1 := by
          intro g
          have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [hu, Finset.sum_pair (by decide)]
        rw [hsum2]
        simp only [heval_cons, zero_mul, zero_add, one_mul]
      rw [hcount_split]
      by_cases hP1 : P1.Nonempty
      · have hdegP1 : ∀ T ∈ P1, T.card + 1 ≤ d := by
          intro T hT
          rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          rcases Finset.mem_filter.mp hS with ⟨hSP, h0S⟩
          have hcard_drop : (drop0 S).card + 1 = S.card := by
            have hbij : (drop0 S).card = (S.erase 0).card := by
              refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
              · intro j hj
                simp only [drop0, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩
              · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
              · intro i hi
                rcases Finset.mem_erase.mp hi with ⟨hne0, hiS⟩
                exact ⟨i.pred hne0, by simp [drop0, hiS], Fin.succ_pred i hne0⟩
            rw [hbij, Finset.card_erase_add_one h0S]
          have := hdeg S hSP
          omega
        rcases hP1 with ⟨T0, hT0⟩
        have hd_pos : 1 ≤ d := by have := hdegP1 T0 hT0; omega
        have hih := reed_muller_nonvanishing k (d - 1) P1 (by omega) ⟨T0, hT0⟩
          (fun T hT => by have := hdegP1 T hT; omega)
        have hsub : Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P1 y ≠ 0) ⊆
            Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P0 y ≠ 0) ∪
            Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P1 y + evalANF P0 y ≠ 0) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
          by_cases h0 : evalANF P0 y = 0
          · right; rw [h0, add_zero]; exact hy
          · left; exact h0
        have hle := Finset.card_le_card hsub
        have hun := Finset.card_union_le
          (Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P0 y ≠ 0))
          (Finset.univ.filter (fun y : Fin k → ZMod 2 => evalANF P1 y + evalANF P0 y ≠ 0))
        have hexp : k + 1 - d = k - (d - 1) := by omega
        rw [hexp]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hP1
        have hP0_ne : P0.Nonempty := by
          rcases hne with ⟨S, hSP⟩
          have h0 : (0 : Fin (k + 1)) ∉ S := by
            intro h0S
            have : drop0 S ∈ P1 := Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSP, h0S⟩, rfl⟩
            rw [hP1] at this
            exact Finset.notMem_empty _ this
          exact ⟨drop0 S, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSP, h0⟩, rfl⟩⟩
        have hdegP0 : ∀ T ∈ P0, T.card ≤ d := by
          intro T hT
          rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          rcases Finset.mem_filter.mp hS with ⟨hSP, h0S⟩
          have hcard_drop : (drop0 S).card = S.card := by
            refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
            · intro j hj
              simp only [drop0, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
            · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
            · intro i hi
              have hne0 : i ≠ 0 := fun h => h0S (h ▸ hi)
              exact ⟨i.pred hne0, by simp [drop0, hi], Fin.succ_pred i hne0⟩
          rw [hcard_drop]; exact hdeg S hSP
        have hP1_zero : ∀ y, evalANF P1 y = 0 := fun y => by simp [hP1, evalANF]
        simp_rw [hP1_zero, zero_add]
        by_cases hdk' : d ≤ k
        · have hih := reed_muller_nonvanishing k d P0 hdk' hP0_ne hdegP0
          have hexp : k + 1 - d = (k - d) + 1 := by omega
          rw [hexp, pow_succ]
          omega
        · have hdeg_k : ∀ T ∈ P0, T.card ≤ k := fun T _ => by
            have := Finset.card_le_univ T; simpa using this
          have hih := reed_muller_nonvanishing k k P0 (le_refl k) hP0_ne hdeg_k
          rw [Nat.sub_self, pow_zero] at hih
          have hexp : k + 1 - d = 0 := by omega
          rw [hexp, pow_zero]
          omega

/-- Corollary for `q = 2` Paige loop (`|M(2)| = 120`): a nonzero degree-`≤ 2` polynomial on `𝔽_2^6`
has at most `48 < 60 = 120 / 2` zeros. -/
theorem paige_q2_zero_bound (P : Finset (Finset (Fin 6)))
    (hne : P.Nonempty) (hdeg : ∀ S ∈ P, S.card ≤ 2) :
    2 * (Finset.univ.filter (fun x : Fin 6 → ZMod 2 => evalANF P x = 0)).card < 120 := by
  have hrm := reed_muller_nonvanishing 6 2 P (by decide) hne hdeg
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 6 → ZMod 2))) (p := fun x => evalANF P x = 0)
  have hcard : (Finset.univ : Finset (Fin 6 → ZMod 2)).card = 64 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hsame : (Finset.univ.filter (fun x : Fin 6 → ZMod 2 => ¬ evalANF P x = 0)).card =
      (Finset.univ.filter (fun x : Fin 6 → ZMod 2 => evalANF P x ≠ 0)).card := rfl
  rw [hsame, hcard] at hcomp
  omega

/-! ### Part 4: Section 6 Equality Characterization (100% Unconditional) -/

/-- Determinant of three vectors in `𝔽_2^3`. -/
def det3 (u v w : Fin 3 → ZMod 2) : ZMod 2 :=
  u 0 * (v 1 * w 2 + v 2 * w 1) +
  u 1 * (v 2 * w 0 + v 0 * w 2) +
  u 2 * (v 0 * w 1 + v 1 * w 0)

theorem det3_eq_zero_iff_dep (u v w : Fin 3 → ZMod 2) :
    det3 u v w = 0 ↔
      u = 0 ∨ v = 0 ∨ w = 0 ∨ u = v ∨ u = w ∨ v = w ∨ u + v + w = 0 := by
  revert u v w
  decide

/-- Exact count of linearly dependent triples in `(𝔽_2^3)^3`: `344 / 512 = 43 / 64`. -/
theorem card_det3_eq_zero :
    (Finset.univ.filter (fun t : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) =>
      det3 t.1 t.2.1 t.2.2 = 0)).card = 344 := by
  have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
  have h2v : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by ext i; exact h2z (v i)
  have hadd_eq : ∀ x y : Fin 3 → ZMod 2, x + y = 0 ↔ x = y := fun x y => by
    constructor
    · intro h; have := congrArg (· + y) h; simpa [add_assoc, h2v] using this
    · rintro rfl; exact h2v x
  have hcard8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hsum : (Finset.univ.filter (fun t : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) =>
      det3 t.1 t.2.1 t.2.2 = 0)).card =
      ∑ u : Fin 3 → ZMod 2, ∑ v : Fin 3 → ZMod 2,
        (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => det3 u v w = 0)).card := by
    rw [Finset.card_filter]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact (Finset.card_filter _ _).symm
  have hinner : ∀ u v : Fin 3 → ZMod 2,
      (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => det3 u v w = 0)).card =
      if u = 0 ∨ v = 0 ∨ u = v then 8 else 4 := by
    intro u v
    by_cases huv : u = 0 ∨ v = 0 ∨ u = v
    · rw [if_pos huv]
      have hall : Finset.univ.filter (fun w : Fin 3 → ZMod 2 => det3 u v w = 0) = Finset.univ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, det3_eq_zero_iff_dep]
        rcases huv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rw [hall, Finset.card_univ, hcard8]
    · rw [if_neg huv]
      push Not at huv
      rcases huv with ⟨hu0, hv0, huv'⟩
      have hset : Finset.univ.filter (fun w : Fin 3 → ZMod 2 => det3 u v w = 0) = {0, u, v, u + v} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, det3_eq_zero_iff_dep,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | rfl | h | rfl | rfl | h)
          · exact absurd h hu0
          · exact absurd h hv0
          · left; rfl
          · exact absurd h huv'
          · right; left; rfl
          · right; right; left; rfl
          · right; right; right
            exact ((hadd_eq (u + v) w).mp h).symm
        · rintro (rfl | rfl | rfl | rfl)
          · right; right; left; rfl
          · right; right; right; right; left; rfl
          · right; right; right; right; right; left; rfl
          · right; right; right; right; right; right; exact h2v (u + v)
      rw [hset]
      have h0u : (0 : Fin 3 → ZMod 2) ≠ u := hu0.symm
      have h0v : (0 : Fin 3 → ZMod 2) ≠ v := hv0.symm
      have h0uv : (0 : Fin 3 → ZMod 2) ≠ u + v := fun h => huv' ((hadd_eq u v).mp h.symm)
      have hu_uv : u ≠ u + v := fun h => hv0 (by
        have := congrArg (u + ·) h; simpa [← add_assoc, h2v] using this.symm)
      have hv_uv : v ≠ u + v := fun h => hu0 (by
        have := congrArg (· + v) h; simpa [add_assoc, h2v] using this.symm)
      rw [Finset.card_insert_of_notMem (by simp [h0u, h0v, h0uv]),
          Finset.card_insert_of_notMem (by simp [huv', hu_uv]),
          Finset.card_insert_of_notMem (by simp [hv_uv]), Finset.card_singleton]
  have hmid : ∀ u : Fin 3 → ZMod 2,
      ∑ v : Fin 3 → ZMod 2, (if u = 0 ∨ v = 0 ∨ u = v then (8 : ℕ) else 4) =
      if u = 0 then 64 else 40 := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      simp only [true_or, ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard8]
    · rw [if_neg hu0]
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 3 → ZMod 2)))
        (p := fun v => v = 0 ∨ u = v) (f := fun v => if u = 0 ∨ v = 0 ∨ u = v then (8 : ℕ) else 4)
      rw [← hsplit]
      have h1set : Finset.univ.filter (fun v : Fin 3 → ZMod 2 => v = 0 ∨ u = v) = {0, u} := by
        ext v; simp [eq_comm]
      have h1card : (Finset.univ.filter (fun v : Fin 3 → ZMod 2 => v = 0 ∨ u = v)).card = 2 := by
        rw [h1set, Finset.card_pair (Ne.symm hu0)]
      have h2card : (Finset.univ.filter (fun v : Fin 3 → ZMod 2 => ¬(v = 0 ∨ u = v))).card = 6 := by
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 3 → ZMod 2))) (p := fun v => v = 0 ∨ u = v)
        rw [Finset.card_univ, hcard8, h1card] at hcomp; omega
      have hs1 : ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 => v = 0 ∨ u = v),
          (if u = 0 ∨ v = 0 ∨ u = v then (8 : ℕ) else 4) = 16 := by
        have : ∀ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 => v = 0 ∨ u = v),
            (if u = 0 ∨ v = 0 ∨ u = v then (8 : ℕ) else 4) = 8 := by
          intro v hv; rw [if_pos (Or.inr (Finset.mem_filter.mp hv).2)]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, h1card]
      have hs2 : ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 => ¬(v = 0 ∨ u = v)),
          (if u = 0 ∨ v = 0 ∨ u = v then (8 : ℕ) else 4) = 24 := by
        have : ∀ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 => ¬(v = 0 ∨ u = v)),
            (if u = 0 ∨ v = 0 ∨ u = v then (8 : ℕ) else 4) = 4 := by
          intro v hv
          have hnv := (Finset.mem_filter.mp hv).2
          rw [if_neg (fun h => h.elim hu0 hnv)]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, h2card]
      omega
  rw [hsum]
  simp_rw [hinner, hmid]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 3 → ZMod 2)))
    (p := fun u => u = 0) (f := fun u => if u = 0 then (64 : ℕ) else 40)
  rw [← hsplit]
  have h0set : Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u = 0) = {0} := by ext u; simp
  have h0card : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u = 0)).card = 1 := by
    rw [h0set, Finset.card_singleton]
  have hncard : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => ¬ u = 0)).card = 7 := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 → ZMod 2))) (p := fun u => u = 0)
    rw [Finset.card_univ, hcard8, h0card] at hcomp; omega
  have hs1 : ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u = 0),
      (if u = 0 then (64 : ℕ) else 40) = 64 := by
    rw [h0set, Finset.sum_singleton]; simp
  have hs2 : ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → ZMod 2 => ¬ u = 0),
      (if u = 0 then (64 : ℕ) else 40) = 280 := by
    have : ∀ u ∈ Finset.univ.filter (fun u : Fin 3 → ZMod 2 => ¬ u = 0),
        (if u = 0 then (64 : ℕ) else 40) = 40 := by
      intro u hu; rw [if_neg (Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hncard]
  omega

section Section6

variable {Q : Type*} [MoufangLoop Q]

/-- **Section 6 Forward Direction (Unconditional)**:
If `Q` is a finite nonassociative Moufang loop with `8 * |N(Q)| = |Q|` and surjective quotient
`π : Q → Qbar` with kernel `Nucleus Q`, then `Qbar` has order 8, exponent 2, and is a commutative
associative group (`≅ C_2^3`). -/
theorem quotient_by_nucleus_exponent_two_abelian [Fintype Q]
    {Qbar : Type*} [MoufangLoop Qbar] [Fintype Qbar]
    (π : Q → Qbar)
    (hmul : ∀ a b, π (a * b) = π a * π b)
    (hsurj : Function.Surjective π)
    (hker : ∀ x : Q, π x = 1 ↔ x ∈ Nucleus Q)
    (hidx8 : 8 * cardSet (Nucleus Q) = Fintype.card Q) :
    Fintype.card Qbar = 8 ∧
    (∀ u : Qbar, u * u = 1) ∧
    (∀ u v : Qbar, u * v = v * u) ∧
    IsAssociative Qbar := by
  classical
  have hone : π 1 = 1 := (hker 1).mpr nucleus_one_mem
  have hinv : ∀ x : Q, π x⁻¹ = (π x)⁻¹ := by
    intro x
    apply MoufangAssoc.mul_left_cancel (x := π x)
    rw [← hmul, mul_inv_self, hone, mul_inv_self]
  set N := Finset.univ.filter (fun k : Q => π k = 1)
  have hN_eq : N.card = cardSet (Nucleus Q) := by
    rw [cardSet_eq_card_filter]
    congr 1; ext x; simp [N, hker]
  have hN_pos : 0 < N.card := Finset.card_pos.mpr ⟨1, by simp [N, hone]⟩
  have hfiber : ∀ u : Qbar, (Finset.univ.filter (fun x : Q => π x = u)).card = N.card := by
    intro u
    rcases hsurj u with ⟨x0, rfl⟩
    have hbij : Finset.univ.filter (fun x : Q => π x = π x0) = N.image (x0 * ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, N]
      constructor
      · intro hy
        refine ⟨x0⁻¹ * y, ?_, mul_inv_cancel_left x0 y⟩
        rw [hmul, hinv, hy, inv_mul_self]
      · rintro ⟨k, hk, rfl⟩
        rw [hmul, hk, MoufangLoop.mul_one]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => MoufangAssoc.mul_left_cancel h)]
  have hcard_Q : Fintype.card Q = N.card * Fintype.card Qbar := by
    have h' : (∑ u : Qbar, (Finset.univ.filter (fun x : Q => π x = u)).card) = Fintype.card Q := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro u1 _ u2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← h']
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard_Qbar : Fintype.card Qbar = 8 := by
    rw [hN_eq] at hcard_Q hN_pos
    have : cardSet (Nucleus Q) * Fintype.card Qbar = cardSet (Nucleus Q) * 8 := by omega
    exact Nat.eq_of_mul_eq_mul_left hN_pos this
  have hexp2 : ∀ u : Qbar, u * u = 1 := by
    intro u
    by_cases hu1 : u = 1
    · rw [hu1, MoufangLoop.mul_one]
    rcases hsurj u with ⟨x, rfl⟩
    have hxN : x ∉ Nucleus Q := fun hx => hu1 ((hker x).mpr hx)
    have hex_y : ∃ y : Q, y ∉ H_x x := by
      by_contra h; push Not at h; exact hxN (fun y z => h y z)
    rcases hex_y with ⟨y, hy⟩
    have hS_lt : cardSet (S_xy x y) < Fintype.card Q := by
      rw [cardSet_eq_card_filter]
      have hne_u : ∃ z : Q, z ∉ S_xy x y := by
        by_contra h; push Not at h; exact hy h
      rcases hne_u with ⟨z, hz⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have : z ∈ Finset.univ.filter (· ∈ S_xy x y) := by rw [heq]; exact Finset.mem_univ z
        exact hz (Finset.mem_filter.mp this).2⟩)
    have hH_lt : cardSet (H_x x) < 4 * N.card := by
      have h2 := cardSet_H_x_le_half_S_xy hy
      omega
    have hfib_in_H : ∀ w ∈ H_x x, ∀ z : Q, π z = π w → z ∈ H_x x := by
      intro w hw z hz
      have hrel : w⁻¹ * z ∈ Nucleus Q := (hker _).mp (by rw [hmul, hinv, hz, inv_mul_self])
      have : z = w * (w⁻¹ * z) := (mul_inv_cancel_left w z).symm
      rw [this]
      exact H_x_mul_mem hw (nucleus_subset_H_x x hrel)
    have hx2_H : x * x ∈ H_x x := H_x_mul_mem (H_x_self_mem x) (H_x_self_mem x)
    have hx3_H : (x * x) * x ∈ H_x x := H_x_mul_mem hx2_H (H_x_self_mem x)
    by_contra hsq_ne
    have h12 : (1 : Qbar) ≠ π x := Ne.symm hu1
    have h13 : (1 : Qbar) ≠ π x * π x := Ne.symm hsq_ne
    have h23 : π x ≠ π x * π x := fun h => hu1 (by
      have h' : π x * 1 = π x * π x := by rw [MoufangLoop.mul_one]; exact h
      exact (MoufangAssoc.mul_left_cancel h').symm)
    by_cases h3 : (π x * π x) * π x = 1
    · set u0 := π x
      have hL3 : ∀ t : Qbar, u0 * (u0 * (u0 * t)) = t := by
        intro t
        have hbol := congrArg (fun p : Equiv.Perm Qbar => p t) (L_bol u0 u0)
        simp only [Equiv.Perm.mul_apply, L_apply, h3, MoufangLoop.one_mul] at hbol
        exact hbol
      have hne_self : ∀ t : Qbar, u0 * t ≠ t := fun t ht => hu1 (by
        have h' : u0 * t = 1 * t := by rw [MoufangLoop.one_mul]; exact ht
        exact MoufangAssoc.mul_right_cancel h')
      have hne_two : ∀ t : Qbar, u0 * (u0 * t) ≠ t := fun t ht => hsq_ne (by
        rw [← left_alt] at ht
        have h' : (u0 * u0) * t = 1 * t := by rw [MoufangLoop.one_mul]; exact ht
        exact MoufangAssoc.mul_right_cancel h')
      have hdvd3 : ∀ (S : Finset Qbar), (∀ t ∈ S, u0 * t ∈ S) → 3 ∣ S.card := by
        intro S
        induction hn : S.card using Nat.strong_induction_on generalizing S with
        | ind m ih =>
          intro hinvS
          by_cases hS : S = ∅
          · rw [← hn, hS]; simp
          · rcases Finset.ne_empty_iff_nonempty.mp hS with ⟨t, ht⟩
            set O : Finset Qbar := {t, u0 * t, u0 * (u0 * t)}
            have hOsub : O ⊆ S := by
              intro w hw
              simp only [O, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact ht
              · exact hinvS t ht
              · exact hinvS _ (hinvS t ht)
            have hOcard : O.card = 3 := by
              have h1 : t ≠ u0 * t := (hne_self t).symm
              have h2 : t ≠ u0 * (u0 * t) := (hne_two t).symm
              have h3' : u0 * t ≠ u0 * (u0 * t) := fun h => hne_self t (MoufangAssoc.mul_left_cancel h).symm
              rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
                  Finset.card_insert_of_notMem (by simp [h3']), Finset.card_singleton]
            set S' := S \ O
            have hS'_inv : ∀ w ∈ S', u0 * w ∈ S' := by
              intro w hw
              rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwO⟩
              refine Finset.mem_sdiff.mpr ⟨hinvS w hwS, ?_⟩
              intro huwO
              apply hwO
              simp only [O, Finset.mem_insert, Finset.mem_singleton] at huwO ⊢
              rcases huwO with h | h | h
              · right; right
                have := congrArg (fun z => u0 * (u0 * z)) h
                rw [hL3] at this; exact this
              · left; exact MoufangAssoc.mul_left_cancel h
              · right; left; exact MoufangAssoc.mul_left_cancel h
            have hcard_eq : S'.card + 3 = S.card := by
              rw [← hOcard]; exact Finset.card_sdiff_add_card_eq_card hOsub
            have h3' : 3 ∣ S'.card := ih S'.card (by omega) S' rfl hS'_inv
            omega
      have h38 := hdvd3 Finset.univ (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, hcard_Qbar] at h38
      omega
    · have h14 : (1 : Qbar) ≠ (π x * π x) * π x := Ne.symm h3
      have h24 : π x ≠ (π x * π x) * π x := fun h => hsq_ne (by
        have h' : 1 * π x = (π x * π x) * π x := by rw [MoufangLoop.one_mul]; exact h
        exact (MoufangAssoc.mul_right_cancel h').symm)
      have h34 : π x * π x ≠ (π x * π x) * π x := fun h => hu1 (by
        have h' : (π x * π x) * 1 = (π x * π x) * π x := by rw [MoufangLoop.mul_one]; exact h
        exact (MoufangAssoc.mul_left_cancel h').symm)
      set U : Finset Qbar := {1, π x, π x * π x, (π x * π x) * π x}
      have hUcard : U.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
      have hU_sub : U.biUnion (fun u => Finset.univ.filter (fun z : Q => π z = u)) ⊆
          Finset.univ.filter (· ∈ H_x x) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hz'⟩
        have hπz : π z = u := (Finset.mem_filter.mp hz').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hfib_in_H 1 (H_x_one_mem x) z (by rw [hπz, hone])
        · exact hfib_in_H x (H_x_self_mem x) z hπz
        · exact hfib_in_H (x * x) hx2_H z (by rw [hπz, hmul])
        · exact hfib_in_H ((x * x) * x) hx3_H z (by rw [hπz, hmul, hmul])
      have hcard_union : (U.biUnion (fun u => Finset.univ.filter (fun z : Q => π z = u))).card =
          4 * N.card := by
        rw [Finset.card_biUnion]
        · simp_rw [hfiber, Finset.sum_const, smul_eq_mul, hUcard]
        · intro u1 _ u2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      have hle := Finset.card_le_card hU_sub
      rw [hcard_union, ← cardSet_eq_card_filter] at hle
      omega
  have hinv_self : ∀ u : Qbar, u⁻¹ = u := fun u => by
    apply MoufangAssoc.mul_left_cancel (x := u); rw [mul_inv_self, hexp2]
  have hcomm : ∀ u v : Qbar, u * v = v * u := fun u v => by
    calc u * v = (u * v)⁻¹ := (hinv_self (u * v)).symm
      _ = v⁻¹ * u⁻¹ := MoufangAssoc.mul_inv_rev u v
      _ = v * u := by rw [hinv_self u, hinv_self v]
  have hassoc : IsAssociative Qbar := by
    have hprod : ∀ u v w : Qbar, (u * v) * (u * w) = v * w := by
      intro u v w
      calc (u * v) * (u * w) = (u * v) * (w * u) := by rw [hcomm u w]
        _ = (u * (v * w)) * u := MoufangLoop.moufang u v w
        _ = u * (u * (v * w)) := hcomm _ u
        _ = (u * u) * (v * w) := (left_alt u (v * w)).symm
        _ = v * w := by rw [hexp2, MoufangLoop.one_mul]
    have hswap : ∀ u v w : Qbar, (u * v) * w = v * (u * w) := by
      intro u v w
      have h := hprod u v (u * w)
      rw [← left_alt, hexp2, MoufangLoop.one_mul] at h
      exact h
    intro u v w
    calc (u * v) * w = (v * u) * w := by rw [hcomm u v]
      _ = u * (v * w) := hswap v u w
  exact ⟨hcard_Qbar, hexp2, hcomm, hassoc⟩

/-- Helper: three linearly independent vectors in `𝔽_2^3` span `𝔽_2^3`. -/
private theorem span_F2_3 {u1 u2 u3 : Fin 3 → ZMod 2}
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (h123 : u1 + u2 + u3 ≠ 0) :
    ∀ v : Fin 3 → ZMod 2,
      ∃ a b c : Bool, v = (if a then u1 else 0) + (if b then u2 else 0) + (if c then u3 else 0) := by
  have h2a : ∀ a : ZMod 2, a + a = 0 := by decide
  have h2z : ∀ x : Fin 3 → ZMod 2, x + x = 0 := fun x => by
    ext i; exact h2a (x i)
  have hadd_eq : ∀ x y : Fin 3 → ZMod 2, x + y = 0 ↔ x = y := fun x y => by
    constructor
    · intro h
      have := congrArg (· + y) h
      simpa [add_assoc, h2z] using this
    · rintro rfl; exact h2z x
  let f : Bool × Bool × Bool → (Fin 3 → ZMod 2) := fun ⟨a, b, c⟩ =>
    (if a then u1 else 0) + (if b then u2 else 0) + (if c then u3 else 0)
  have hinj : Function.Injective f := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ heq
    have hsum : f (a1, b1, c1) + f (a2, b2, c2) = 0 := by rw [heq, h2z]
    have hxor : ∀ (p q : Bool) (u : Fin 3 → ZMod 2),
        (if p then u else 0) + (if q then u else 0) = if xor p q then u else 0 := by
      intro p q u; cases p <;> cases q <;> simp [h2z]
    have hcomb : (if xor a1 a2 then u1 else 0) + (if xor b1 b2 then u2 else 0) +
        (if xor c1 c2 then u3 else 0) = 0 := by
      rw [← hxor, ← hxor, ← hxor]
      calc ((if a1 then u1 else 0) + (if a2 then u1 else 0)) +
              ((if b1 then u2 else 0) + (if b2 then u2 else 0)) +
              ((if c1 then u3 else 0) + (if c2 then u3 else 0))
          = f (a1, b1, c1) + f (a2, b2, c2) := by dsimp [f]; abel
        _ = 0 := hsum
    have hx0 : xor a1 a2 = false ∧ xor b1 b2 = false ∧ xor c1 c2 = false := by
      cases ha : xor a1 a2 <;> cases hb : xor b1 b2 <;> cases hc : xor c1 c2
      · exact ⟨rfl, rfl, rfl⟩
      · simp [ha, hb, hc] at hcomb; exact absurd hcomb h3
      · simp [ha, hb, hc] at hcomb; exact absurd hcomb h2
      · simp [ha, hb, hc, hadd_eq] at hcomb; exact absurd hcomb h23
      · simp [ha, hb, hc] at hcomb; exact absurd hcomb h1
      · simp [ha, hb, hc, hadd_eq] at hcomb; exact absurd hcomb h13
      · simp [ha, hb, hc, hadd_eq] at hcomb; exact absurd hcomb h12
      · simp [ha, hb, hc] at hcomb; exact absurd hcomb h123
    have hbool : ∀ p q : Bool, xor p q = false → p = q := by decide
    exact Prod.ext (hbool _ _ hx0.1) (Prod.ext (hbool _ _ hx0.2.1) (hbool _ _ hx0.2.2))
  have hcard : Fintype.card (Bool × Bool × Bool) = Fintype.card (Fin 3 → ZMod 2) := by decide
  have hsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  intro v
  rcases hsurj v with ⟨⟨a, b, c⟩, rfl⟩
  exact ⟨a, b, c, rfl⟩

/-- **Section 6 Converse & Determinant Indicator (Unconditional)**:
If `Q` is a finite nonassociative Moufang loop with surjective homomorphism `π : Q → (Fin 3 → ZMod 2)`
whose kernel is `Nucleus Q`, then `Assoc x y z ↔ det3 (π x) (π y) (π z) = 0`. -/
theorem assoc_iff_det3_eq_zero
    (π : Q → (Fin 3 → ZMod 2))
    (hmul : ∀ a b, π (a * b) = π a + π b)
    (hker : ∀ x : Q, π x = 0 ↔ x ∈ Nucleus Q) :
    ∀ x y z : Q, Assoc x y z ↔ det3 (π x) (π y) (π z) = 0 := by
  have hone : π 1 = 0 := (hker 1).mpr nucleus_one_mem
  have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
  have h2v : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by ext i; exact h2z (v i)
  have hinv : ∀ x : Q, π x⁻¹ = π x := by
    intro x
    have h := hmul x x⁻¹
    rw [mul_inv_self, hone] at h
    have := congrArg (π x + ·) h
    simpa [← add_assoc, h2v] using this.symm
  have hmul_nuc_right : ∀ x y z n : Q, n ∈ Nucleus Q → Assoc x y z → Assoc x y (z * n) := by
    intro x y z n hn hass
    unfold Assoc at hass ⊢
    have h1 := (mem_nucleus_iff.mp hn (x * y) z).2.2
    have h2 := (mem_nucleus_iff.mp hn y z).2.2
    have h3 := (mem_nucleus_iff.mp hn x (y * z)).2.2
    calc (x * y) * (z * n) = ((x * y) * z) * n := h1.symm
      _ = (x * (y * z)) * n := by rw [hass]
      _ = x * ((y * z) * n) := h3
      _ = x * (y * (z * n)) := by rw [h2]
  have hsame_fiber : ∀ x y : Q, π x = π y → ∃ n ∈ Nucleus Q, y = x * n := by
    intro x y hxy
    refine ⟨x⁻¹ * y, (hker _).mp ?_, (mul_inv_cancel_left x y).symm⟩
    rw [hmul, hinv, hxy, h2v]
  have hFmap_aut : ∀ x y u v : Q, Fmap x y (u * v) = Fmap x y u * Fmap x y v := by
    intro x y u v
    have hc : compC x y ∈ Nucleus Q := (hker _).mp (by
      simp only [compC, hmul, hinv]
      calc π y + π x + (π x + π y) = (π x + π y) + (π x + π y) := by abel
        _ = 0 := h2v _)
    have hps := pseudo_mul x y u v
    have hnc := (mem_nucleus_iff.mp hc (Fmap x y u) (Fmap x y v)).2.2
    rw [← hnc] at hps
    exact (MoufangAssoc.mul_right_cancel hps).symm
  intro x y z
  rw [det3_eq_zero_iff_dep]
  constructor
  · intro hass
    by_contra hdep
    push Not at hdep
    rcases hdep with ⟨hx0, hy0, hz0, hxy, hxz, hyz, hsum⟩
    have hspan := span_F2_3 hx0 hy0 hz0 hxy hxz hyz hsum
    have hgen : ∀ (S : Set Q), (∀ u v, u ∈ S → v ∈ S → u * v ∈ S) →
        x ∈ S → y ∈ S → z ∈ S → Nucleus Q ⊆ S → ∀ w : Q, w ∈ S := by
      intro S hmulS hxS hyS hzS hNS w
      rcases hspan (π w) with ⟨a, b, c, hπw⟩
      set xa := if a then x else 1
      set yb := if b then y else 1
      set zc := if c then z else 1
      have hxa : xa ∈ S := by cases a <;> simp [xa, hxS, hNS nucleus_one_mem]
      have hyb : yb ∈ S := by cases b <;> simp [yb, hyS, hNS nucleus_one_mem]
      have hzc : zc ∈ S := by cases c <;> simp [zc, hzS, hNS nucleus_one_mem]
      have hπ_prod : π ((xa * yb) * zc) = π w := by
        rw [hmul, hmul, hπw]
        cases a <;> cases b <;> cases c <;> simp [xa, yb, zc, hone]
      rcases hsame_fiber ((xa * yb) * zc) w hπ_prod with ⟨n, hn, rfl⟩
      exact hmulS _ _ (hmulS _ _ (hmulS _ _ hxa hyb) hzc) (hNS hn)
    have hxy_all : ∀ w : Q, Assoc x y w := by
      intro w
      rw [assoc_iff_Fmap_fix]
      exact hgen {w | Fmap x y w = w}
        (fun u v hu hv => by show Fmap x y (u * v) = u * v; rw [hFmap_aut, hu, hv])
        ((assoc_iff_Fmap_fix x y x).mp (assoc_self_outer x y))
        ((assoc_iff_Fmap_fix x y y).mp (assoc_self_right x y))
        ((assoc_iff_Fmap_fix x y z).mp hass)
        (fun n hn => (assoc_iff_Fmap_fix x y n).mp (mem_nucleus_iff.mp hn x y).2.2)
        w
    have hxz_all : ∀ w : Q, Assoc x z w := by
      intro w
      rw [assoc_iff_Fmap_fix]
      exact hgen {w | Fmap x z w = w}
        (fun u v hu hv => by show Fmap x z (u * v) = u * v; rw [hFmap_aut, hu, hv])
        ((assoc_iff_Fmap_fix x z x).mp (assoc_self_outer x z))
        ((assoc_iff_Fmap_fix x z y).mp (assoc_swap23 hass))
        ((assoc_iff_Fmap_fix x z z).mp (assoc_self_right x z))
        (fun n hn => (assoc_iff_Fmap_fix x z n).mp (mem_nucleus_iff.mp hn x z).2.2)
        w
    have hx_nuc : x ∈ Nucleus Q := by
      intro u v
      have hu : u ∈ H_x x := hgen (H_x x) (fun a b ha hb => H_x_mul_mem ha hb)
        (H_x_self_mem x) hxy_all hxz_all (nucleus_subset_H_x x) u
      exact hu v
    exact hx0 ((hker x).mpr hx_nuc)
  · rintro (hx0 | hy0 | hz0 | hxy | hxz | hyz | hsum)
    · exact ((hker x).mp hx0) y z
    · exact (mem_nucleus_iff.mp ((hker y).mp hy0) x z).2.1
    · exact (mem_nucleus_iff.mp ((hker z).mp hz0) x y).2.2
    · rcases hsame_fiber x y hxy with ⟨n, hn, rfl⟩
      exact assoc_swap23 (hmul_nuc_right x z x n hn (assoc_self_outer x z))
    · rcases hsame_fiber x z hxz with ⟨n, hn, rfl⟩
      exact hmul_nuc_right x y x n hn (assoc_self_outer x y)
    · rcases hsame_fiber y z hyz with ⟨n, hn, rfl⟩
      exact hmul_nuc_right x y y n hn (assoc_self_right x y)
    · have hπz : π (x * y) = π z := by
        rw [hmul]
        have := congrArg (· + π z) hsum
        simpa [add_assoc, h2v] using this
      rcases hsame_fiber (x * y) z hπz with ⟨n, hn, rfl⟩
      have hxyxy : Assoc x y (x * y) := assoc_swap12 (mul_H_x_subset_S_xy (x := y) (y := x) (H_x_self_mem y))
      exact hmul_nuc_right x y (x * y) n hn hxyxy

/-- **Section 6 Converse Probability**:
If `Q` is a finite Moufang loop with `Q / N(Q) ≅ C_2^3`, then `assocProb Q = 43/64`. -/
theorem assocProb_eq_of_quotient_C2_3 [Fintype Q]
    (π : Q → (Fin 3 → ZMod 2))
    (hmul : ∀ a b, π (a * b) = π a + π b)
    (hsurj : Function.Surjective π)
    (hker : ∀ x : Q, π x = 0 ↔ x ∈ Nucleus Q) :
    assocProb Q = 43 / 64 := by
  classical
  have hiff := assoc_iff_det3_eq_zero π hmul hker
  have hone : π 1 = 0 := (hker 1).mpr nucleus_one_mem
  have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
  have h2v : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by ext i; exact h2z (v i)
  have hinv : ∀ x : Q, π x⁻¹ = π x := by
    intro x
    have h := hmul x x⁻¹; rw [mul_inv_self, hone] at h
    have := congrArg (π x + ·) h
    simpa [← add_assoc, h2v] using this.symm
  set N := Finset.univ.filter (fun k : Q => π k = 0)
  have hN_pos : 0 < N.card := Finset.card_pos.mpr ⟨1, by simp [N, hone]⟩
  have hfiber : ∀ u : Fin 3 → ZMod 2, (Finset.univ.filter (fun x : Q => π x = u)).card = N.card := by
    intro u
    rcases hsurj u with ⟨x0, rfl⟩
    have hbij : Finset.univ.filter (fun x : Q => π x = π x0) = N.image (x0 * ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, N]
      constructor
      · intro hy
        refine ⟨x0⁻¹ * y, ?_, mul_inv_cancel_left x0 y⟩
        rw [hmul, hinv, hy, h2v]
      · rintro ⟨k, hk, rfl⟩
        rw [hmul, hk, add_zero]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => MoufangAssoc.mul_left_cancel h)]
  have hcard_Q : Fintype.card Q = 8 * N.card := by
    have h' : (∑ u : Fin 3 → ZMod 2, (Finset.univ.filter (fun x : Q => π x = u)).card) = Fintype.card Q := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro u1 _ u2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← h']
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by decide
    rw [h8]
  set pi3 : Q × Q × Q → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
    fun t => (π t.1, π t.2.1, π t.2.2)
  set D3 := Finset.univ.filter
    (fun t : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) => det3 t.1 t.2.1 t.2.2 = 0)
  have hgood : (Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)).card =
      344 * N.card ^ 3 := by
    have hdecomp : (Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)).card =
        ∑ u ∈ D3, (Finset.univ.filter (fun t : Q × Q × Q => pi3 t = u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, D3, pi3]
        constructor
        · intro ht; exact ⟨(π t.1, π t.2.1, π t.2.2), (hiff t.1 t.2.1 t.2.2).mp ht, rfl⟩
        · rintro ⟨⟨a, b, c⟩, hu, htu⟩
          rw [hiff]
          have h1 : π t.1 = a := congrArg Prod.fst htu
          have h2 : π t.2.1 = b := congrArg (fun p => p.2.1) htu
          have h3 : π t.2.2 = c := congrArg (fun p => p.2.2) htu
          rw [h1, h2, h3]
          exact hu
      · intro u1 _ u2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    have hfib3 : ∀ u : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        (Finset.univ.filter (fun t : Q × Q × Q => pi3 t = u)).card = N.card ^ 3 := by
      intro ⟨a, b, c⟩
      have hprod : Finset.univ.filter (fun t : Q × Q × Q => pi3 t = (a, b, c)) =
          (Finset.univ.filter (fun x => π x = a)) ×ˢ
          ((Finset.univ.filter (fun y => π y = b)) ×ˢ
           (Finset.univ.filter (fun z => π z = c))) := by
        ext ⟨x, y, z⟩; simp [pi3, Prod.mk.injEq]
      rw [hprod, Finset.card_product, Finset.card_product, hfiber a, hfiber b, hfiber c]; ring
    rw [hdecomp]
    simp_rw [hfib3, Finset.sum_const, smul_eq_mul]
    rw [card_det3_eq_zero]
  have hprob : assocProb Q =
      ((Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)).card : ℚ) /
      ((Fintype.card Q : ℚ) ^ 3) := by
    unfold assocProb; congr 2
  rw [hprob, hgood, hcard_Q]
  have hN_ne : (N.card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN_pos)
  push_cast
  field_simp [hN_ne]
  norm_num

end Section6

/-! ### Part 5: Explicit Extremizer `M(D_8, 2) = CheinLoop (DihedralGroup 4)` (Section 6.2) -/

/-- The explicit 16-element extremal Moufang loop `M(D_8, 2) = CheinLoop (DihedralGroup 4)`. -/
abbrev ExtremalLoop16 := CheinLoop (DihedralGroup 4)

/-- Projection `M(D_8, 2) → 𝔽_2^3`: `(r^a s^b, i) ↦ (a mod 2, b, i)`. -/
def extremalProj : ExtremalLoop16 → (Fin 3 → ZMod 2)
  | ⟨DihedralGroup.r a, i⟩  => ![((a.val : ℕ) : ZMod 2), 0, if i then 1 else 0]
  | ⟨DihedralGroup.sr a, i⟩ => ![((a.val : ℕ) : ZMod 2), 1, if i then 1 else 0]

theorem card_extremalLoop16 : Fintype.card ExtremalLoop16 = 16 := by
  rw [card_cheinLoop, DihedralGroup.card]

theorem extremalLoop16_nonassoc : ¬ IsAssociative ExtremalLoop16 := by
  intro hass
  have h := hass ⟨DihedralGroup.r 1, false⟩ ⟨DihedralGroup.sr 0, false⟩ ⟨DihedralGroup.r 0, true⟩
  rw [CheinLoop.assoc_iff] at h
  revert h
  decide

theorem extremalLoop16_proj_mul (x y : ExtremalLoop16) :
    extremalProj (x * y) = extremalProj x + extremalProj y := by
  revert x y
  decide

theorem extremalLoop16_proj_surj : Function.Surjective extremalProj := by
  intro v
  fin_cases v <;> first
    | exact ⟨⟨DihedralGroup.r 0, false⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.r 0, true⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.r 1, false⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.r 1, true⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.sr 0, false⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.sr 0, true⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.sr 1, false⟩, by decide⟩
    | exact ⟨⟨DihedralGroup.sr 1, true⟩, by decide⟩

theorem extremalLoop16_proj_ker (x : ExtremalLoop16) :
    extremalProj x = 0 ↔ x ∈ Nucleus ExtremalLoop16 := by
  constructor
  · intro hx
    have hcase : x = ⟨DihedralGroup.r 0, false⟩ ∨ x = ⟨DihedralGroup.r 2, false⟩ := by
      revert x hx; decide
    rcases hcase with rfl | rfl
    · exact nucleus_one_mem
    · apply CheinLoop.center_mem_nucleus
      rw [Subgroup.mem_center_iff]
      intro g; revert g; decide
  · intro hx
    by_contra hne
    have h1 := hx ⟨DihedralGroup.r 1, false⟩ ⟨DihedralGroup.sr 0, false⟩
    have h2 := hx ⟨DihedralGroup.r 1, false⟩ ⟨DihedralGroup.r 0, true⟩
    have h3 := hx ⟨DihedralGroup.sr 0, false⟩ ⟨DihedralGroup.r 0, true⟩
    unfold Assoc at h1 h2 h3
    clear hx
    revert x hne h1 h2 h3
    decide

/-- **Sharpness Theorem (Section 6.2)**:
`M(D_8, 2) = CheinLoop (DihedralGroup 4)` is a nonassociative Moufang loop of order 16
with `assocProb = 43 / 64`, whose associativity indicator equals `det3 (extremalProj ·)` on
all `16^3 = 4096` triples. -/
theorem extremalLoop16_sharpness :
    Fintype.card ExtremalLoop16 = 16 ∧
    ¬ IsAssociative ExtremalLoop16 ∧
    assocProb ExtremalLoop16 = 43 / 64 ∧
    (∀ x y z : ExtremalLoop16,
      Assoc x y z ↔ det3 (extremalProj x) (extremalProj y) (extremalProj z) = 0) :=
  ⟨card_extremalLoop16,
   extremalLoop16_nonassoc,
   assocProb_eq_of_quotient_C2_3 extremalProj extremalLoop16_proj_mul extremalLoop16_proj_surj
     extremalLoop16_proj_ker,
   assoc_iff_det3_eq_zero extremalProj extremalLoop16_proj_mul extremalLoop16_proj_ker⟩

end MoufangAssoc
