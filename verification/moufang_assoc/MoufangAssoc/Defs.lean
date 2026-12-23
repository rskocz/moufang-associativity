import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Moufang Loops, Translations, Autotopisms, and Half-Size Counting

This module establishes the foundational theory of finite Moufang loops from scratch
(Section 1 of `Moufang-Associativity.tex`), completely unconditionally with zero custom axioms:
- `MoufangLoop Q`: loop with two-sided inverse property and the two equivalent Moufang laws.
- Symmetry of associating triples (`assoc_symm`, `assoc_inv_right`, `assoc_inv_left`, `assoc_inv_mid`).
- Closure of Bruck's adjoint subloop `H_x` (`H_x_mul_mem`) and coset inclusion `y * u ∈ S_{x,y}`.
- Section 1.1 translation & autotopism identities (`eq:pseudo`: `pseudo_mul`, `B_conj_L`, `F_sandwich`).
- Lemma 1 (`half_size_counting`): if every proper `S_{x,y}` has size ≤ |Q|/2, then
  `assocProb Q ≤ 43 / 64`, with equality forcing `8 * |N(Q)| = |Q|`.
- Quotient monotonicity (`assocProb_le_of_surjective`) and equality lifting
  (`nucleus_preimage_of_eq_prob`).
-/

namespace MoufangAssoc

/-- A Moufang loop: a loop with the left/right inverse property and the Moufang laws.
(As noted in Section 1 of the paper, `moufang` and `moufang_left` are equivalent under
the inverse property.) -/
class MoufangLoop (Q : Type*) extends Mul Q, One Q, Inv Q where
  one_mul : ∀ x : Q, 1 * x = x
  mul_one : ∀ x : Q, x * 1 = x
  inv_mul_cancel_left : ∀ x y : Q, x⁻¹ * (x * y) = y
  mul_inv_cancel_right : ∀ x y : Q, (x * y) * y⁻¹ = x
  moufang : ∀ x y z : Q, (x * y) * (z * x) = (x * (y * z)) * x
  moufang_left : ∀ x y z : Q, ((x * y) * x) * z = x * (y * (x * z))

attribute [simp] MoufangLoop.one_mul MoufangLoop.mul_one
  MoufangLoop.inv_mul_cancel_left MoufangLoop.mul_inv_cancel_right

section BasicIdentities

variable {Q : Type*} [MoufangLoop Q]

@[simp] theorem mul_inv_self (x : Q) : x * x⁻¹ = 1 := by
  have := MoufangLoop.mul_inv_cancel_right (1 : Q) x
  simpa using this

@[simp] theorem inv_mul_self (x : Q) : x⁻¹ * x = 1 := by
  have := MoufangLoop.inv_mul_cancel_left x (1 : Q)
  simpa using this

@[simp] theorem inv_inv (x : Q) : x⁻¹⁻¹ = x := by
  have h := MoufangLoop.inv_mul_cancel_left x⁻¹ x
  rw [inv_mul_self, MoufangLoop.mul_one] at h
  exact h

@[simp] theorem inv_one : (1 : Q)⁻¹ = 1 := by
  have h := mul_inv_self (1 : Q)
  rw [MoufangLoop.one_mul] at h
  exact h

theorem mul_left_cancel {x y z : Q} (h : x * y = x * z) : y = z := by
  have := congrArg (x⁻¹ * ·) h
  simpa using this

theorem mul_right_cancel {x y z : Q} (h : y * x = z * x) : y = z := by
  have := congrArg (· * x⁻¹) h
  simpa using this

@[simp] theorem mul_inv_cancel_left (x y : Q) : x * (x⁻¹ * y) = y := by
  have := MoufangLoop.inv_mul_cancel_left x⁻¹ y
  simpa using this

@[simp] theorem inv_mul_cancel_right (x y : Q) : (x * y⁻¹) * y = x := by
  have := MoufangLoop.mul_inv_cancel_right x y⁻¹
  simpa using this

/-- Anti-automorphic inverse property `(x * y)⁻¹ = y⁻¹ * x⁻¹`. -/
@[simp] theorem mul_inv_rev (x y : Q) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  apply mul_left_cancel (x := x * y)
  rw [mul_inv_self]
  have h1 : (x * y) * y⁻¹ = x := MoufangLoop.mul_inv_cancel_right x y
  have h2 : (x * y)⁻¹ * x = y⁻¹ := by
    apply mul_left_cancel (x := x * y)
    rw [mul_inv_cancel_left, h1]
  have h3 : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
    apply mul_right_cancel (x := x)
    rw [h2, inv_mul_cancel_right]
  rw [← h3, mul_inv_self]

/-- Flexibility `(x * y) * x = x * (y * x)`. -/
theorem flexible (x y : Q) : (x * y) * x = x * (y * x) := by
  have h := MoufangLoop.moufang x 1 y
  simpa using h.symm

/-- Right Moufang law `((x * y) * z) * y = x * (y * (z * y))`. -/
theorem moufang_right (x y z : Q) : ((x * y) * z) * y = x * (y * (z * y)) := by
  have h := MoufangLoop.moufang_left y⁻¹ z⁻¹ x⁻¹
  have h' := congrArg Inv.inv h
  simp only [mul_inv_rev, inv_inv] at h'
  exact h'.symm

/-- Alternative Moufang form `(x * y) * (z * x) = x * ((y * z) * x)`. -/
theorem moufang' (x y z : Q) : (x * y) * (z * x) = x * ((y * z) * x) := by
  rw [MoufangLoop.moufang, flexible]

/-- Left alternative law `(x * x) * y = x * (x * y)`. -/
theorem left_alt (x y : Q) : (x * x) * y = x * (x * y) := by
  have h := MoufangLoop.moufang_left x 1 y
  simpa using h

/-- Right alternative law `(y * x) * x = y * (x * x)`. -/
theorem right_alt (x y : Q) : (y * x) * x = y * (x * x) := by
  have h := moufang_right y x 1
  simpa using h

/-- Left translation permutation `L x (t) = x * t`. -/
def L (x : Q) : Equiv.Perm Q where
  toFun := (x * ·)
  invFun := (x⁻¹ * ·)
  left_inv := MoufangLoop.inv_mul_cancel_left x
  right_inv := mul_inv_cancel_left x

/-- Right translation permutation `R x (t) = t * x`. -/
def R (x : Q) : Equiv.Perm Q where
  toFun := (· * x)
  invFun := (· * x⁻¹)
  left_inv := fun t => MoufangLoop.mul_inv_cancel_right t x
  right_inv := fun t => inv_mul_cancel_right t x

@[simp] theorem L_apply (x t : Q) : L x t = x * t := rfl
@[simp] theorem L_symm_apply (x t : Q) : (L x)⁻¹ t = x⁻¹ * t := rfl
@[simp] theorem R_apply (x t : Q) : R x t = t * x := rfl
@[simp] theorem R_symm_apply (x t : Q) : (R x)⁻¹ t = t * x⁻¹ := rfl

@[simp] theorem L_inv (x : Q) : L x⁻¹ = (L x)⁻¹ := by
  ext t; rfl

@[simp] theorem R_inv (x : Q) : R x⁻¹ = (R x)⁻¹ := by
  ext t; rfl

@[simp] theorem L_one : L (1 : Q) = 1 := by
  ext t; simp

@[simp] theorem R_one : R (1 : Q) = 1 := by
  ext t; simp

theorem L_comm_R (x : Q) : L x * R x = R x * L x := by
  ext t; simp [Equiv.Perm.mul_apply, flexible]

theorem L_bol (x y : Q) : L x * L y * L x = L ((x * y) * x) := by
  ext t; simp [Equiv.Perm.mul_apply, MoufangLoop.moufang_left]

theorem R_bol (x y : Q) : R y * R x * R y = R (y * (x * y)) := by
  ext t; simp [Equiv.Perm.mul_apply, moufang_right]

/-! ### Section 1.1: Autotopism & pseudo-automorphism identity (`eq:pseudo`) -/

/-- The inner mapping `F_{x,y} = L_{xy}⁻¹ L_x L_y`. -/
def Fmap (x y : Q) : Equiv.Perm Q := (L (x * y))⁻¹ * L x * L y

/-- The companion `c_{x,y} = (yx)(xy)⁻¹`. -/
def compC (x y : Q) : Q := (y * x) * (x * y)⁻¹

/-- The map `B_{x,y} = R_{c_{x,y}} ∘ F_{x,y}`. -/
def Bmap (x y : Q) : Equiv.Perm Q := R (compC x y) * Fmap x y

@[simp] theorem Fmap_one (x y : Q) : Fmap x y 1 = 1 := by
  simp only [Fmap, Equiv.Perm.mul_apply, L_apply, L_symm_apply, MoufangLoop.mul_one, inv_mul_self]

/-- First Moufang translation identity: `L_{a*b} = L_a R_a L_b R_a⁻¹`. -/
theorem L_mul_eq_P_L_Rinv (a b : Q) : L (a * b) = L a * R a * L b * (R a)⁻¹ := by
  ext t
  simp only [Equiv.Perm.mul_apply, L_apply, R_apply, R_symm_apply]
  have h := MoufangLoop.moufang a b (t * a⁻¹)
  rw [inv_mul_cancel_right] at h
  rw [h, flexible]

/-- Second Moufang translation identity: `L_{a*b} = R_b⁻¹ L_a L_b R_b`. -/
theorem L_mul_eq_Rinv_L_P (a b : Q) : L (a * b) = (R b)⁻¹ * L a * L b * R b := by
  have h1 := L_mul_eq_P_L_Rinv b⁻¹ ((b * a) * b)
  have hba : b⁻¹ * ((b * a) * b) = a * b := by
    rw [flexible, MoufangLoop.inv_mul_cancel_left]
  rw [hba] at h1
  rw [h1, ← L_bol b a]
  ext t
  simp only [Equiv.Perm.mul_apply, L_apply, R_apply, R_symm_apply, inv_inv]
  rw [← flexible b⁻¹ (b * (a * (b * (t * b)))), MoufangLoop.inv_mul_cancel_left]

/-- Key autotopism identity `(L_w u)(R_w v) = (L_w R_w)(u * v)`. -/
theorem T_autotopism (w u v : Q) : (L w u) * (R w v) = (L w * R w) (u * v) := by
  simp [Equiv.Perm.mul_apply, moufang']

/-- Inverse autotopism: `((L_w)⁻¹ u) * ((R_w)⁻¹ v) = (L_w * R_w)⁻¹ (u * v)`. -/
theorem T_inv_autotopism (w u v : Q) :
    ((L w)⁻¹ u) * ((R w)⁻¹ v) = (L w * R w)⁻¹ (u * v) := by
  have h := T_autotopism w⁻¹ u v
  have hinv : (L w * R w)⁻¹ = L w⁻¹ * R w⁻¹ := by
    rw [_root_.mul_inv_rev, ← R_inv, ← L_inv, L_comm_R]
  rw [hinv]
  simpa using h

/-- Composition of two autotopisms is an autotopism. -/
theorem autotopism_comp {F1 B1 C1 F2 B2 C2 : Equiv.Perm Q}
    (h1 : ∀ u v, F1 u * B1 v = C1 (u * v))
    (h2 : ∀ u v, F2 u * B2 v = C2 (u * v)) :
    ∀ u v, (F1 * F2) u * (B1 * B2) v = (C1 * C2) (u * v) := by
  intro u v
  simp only [Equiv.Perm.mul_apply]
  rw [h1, h2]

/-- `B_{x,y}` equals `R_{xy}⁻¹ R_x R_y` and `(F_{x,y}, B_{x,y}, B_{x,y})` is an autotopism! -/
theorem Fmap_Bmap_autotopism (x y : Q) :
    ∀ u v : Q, (Fmap x y u) * ((R (x * y))⁻¹ * R x * R y) v =
      ((L (x * y) * R (x * y))⁻¹ * (L x * R x) * (L y * R y)) (u * v) := by
  have h1 := autotopism_comp (T_autotopism x) (T_autotopism y)
  have h2 := autotopism_comp (T_inv_autotopism (x * y)) h1
  intro u v
  simpa [Fmap, mul_assoc] using h2 u v

theorem Bmap_eq_R (x y : Q) :
    Bmap x y = (R (x * y))⁻¹ * R x * R y := by
  have h := Fmap_Bmap_autotopism x y
  have hBC : (R (x * y))⁻¹ * R x * R y =
      (L (x * y) * R (x * y))⁻¹ * (L x * R x) * (L y * R y) := by
    ext v
    have hv := h 1 v
    rw [Fmap_one, MoufangLoop.one_mul, MoufangLoop.one_mul] at hv
    exact hv
  ext u
  have hu := h u 1
  rw [MoufangLoop.mul_one, ← hBC] at hu
  simp only [Bmap, compC, Equiv.Perm.mul_apply, R_apply, R_symm_apply, MoufangLoop.one_mul] at hu ⊢
  exact hu

/-- Equation (1), first part (`eq:pseudo`): `F(u) * (F(v) * c) = F(u * v) * c`. -/
theorem pseudo_mul (x y u v : Q) :
    (Fmap x y u) * ((Fmap x y v) * compC x y) = (Fmap x y (u * v)) * compC x y := by
  have h := Fmap_Bmap_autotopism x y u v
  have hBC : (R (x * y))⁻¹ * R x * R y =
      (L (x * y) * R (x * y))⁻¹ * (L x * R x) * (L y * R y) := by
    ext t
    have ht := Fmap_Bmap_autotopism x y 1 t
    rw [Fmap_one, MoufangLoop.one_mul, MoufangLoop.one_mul] at ht
    exact ht
  rw [← hBC, ← Bmap_eq_R] at h
  simpa [Bmap, Equiv.Perm.mul_apply] using h

/-- Equation (1), second part (`eq:pseudo`): `B L_u B⁻¹ = L_{F(u)}`. -/
theorem B_conj_L (x y u : Q) :
    Bmap x y * L u * (Bmap x y)⁻¹ = L (Fmap x y u) := by
  ext t
  simp only [Equiv.Perm.mul_apply, L_apply]
  have hB : ∀ a b, Bmap x y (a * b) = Fmap x y a * Bmap x y b := by
    intro a b
    simpa [Bmap, Equiv.Perm.mul_apply] using (pseudo_mul x y a b).symm
  rw [hB]
  change Fmap x y u * (Bmap x y) ((Bmap x y).symm t) = Fmap x y u * t
  rw [Equiv.apply_symm_apply]

/-- Sandwich identity for `F`: `F(u * v * u) = F(u) * F(v) * F(u)`. -/
theorem F_sandwich (x y u v : Q) :
    Fmap x y ((u * v) * u) = (Fmap x y u * Fmap x y v) * Fmap x y u := by
  have h1 : Bmap x y * (L u * L v * L u) * (Bmap x y)⁻¹ = L (Fmap x y ((u * v) * u)) := by
    rw [L_bol, B_conj_L]
  have h2 : Bmap x y * (L u * L v * L u) * (Bmap x y)⁻¹ =
      L (Fmap x y u) * L (Fmap x y v) * L (Fmap x y u) := by
    have cu := B_conj_L x y u
    have cv := B_conj_L x y v
    rw [← cu, ← cv]
    group
  rw [h2, L_bol] at h1
  have := congrArg (fun p : Equiv.Perm Q => p 1) h1
  simpa using this.symm

/-- `F` preserves inverses: `F(u⁻¹) = (F u)⁻¹`. -/
theorem Fmap_inv (x y u : Q) : Fmap x y u⁻¹ = (Fmap x y u)⁻¹ := by
  have h := pseudo_mul x y u u⁻¹
  rw [mul_inv_self, Fmap_one, MoufangLoop.one_mul] at h
  have h2 := congrArg ((Fmap x y u)⁻¹ * ·) h
  rw [MoufangLoop.inv_mul_cancel_left] at h2
  have h3 := congrArg (· * (compC x y)⁻¹) h2
  simp only [MoufangLoop.mul_inv_cancel_right] at h3
  exact h3

/-! ### Symmetry of associating triples and Bruck's adjoint subloop `H_x` -/

/-- The associating predicate `(x * y) * z = x * (y * z)`. -/
def Assoc (x y z : Q) : Prop := (x * y) * z = x * (y * z)

theorem assoc_iff_Fmap_fix (x y z : Q) : Assoc x y z ↔ Fmap x y z = z := by
  constructor
  · intro h
    simp only [Fmap, Equiv.Perm.mul_apply, L_apply, L_symm_apply]
    rw [← h, MoufangLoop.inv_mul_cancel_left]
  · intro h
    simp only [Fmap, Equiv.Perm.mul_apply, L_apply, L_symm_apply] at h
    have := congrArg ((x * y) * ·) h
    rw [mul_inv_cancel_left] at this
    exact this.symm

theorem assoc_inv_right {x y z : Q} (h : Assoc x y z) : Assoc x y z⁻¹ := by
  rw [assoc_iff_Fmap_fix] at h ⊢
  rw [Fmap_inv, h]

theorem assoc_rev_inv {x y z : Q} (h : Assoc x y z) : Assoc z⁻¹ y⁻¹ x⁻¹ := by
  unfold Assoc at h ⊢
  have h' := congrArg Inv.inv h
  simp only [mul_inv_rev] at h'
  exact h'.symm

theorem assoc_inv_left {x y z : Q} (h : Assoc x y z) : Assoc x⁻¹ y z := by
  have h1 := assoc_rev_inv h
  have h2 := assoc_inv_right h1
  have h3 := assoc_rev_inv h2
  simpa using h3

theorem assoc_mul_left_shift {x y z : Q} (h : Assoc x y z) : Assoc (x * y) z x := by
  unfold Assoc at h ⊢
  rw [h, ← MoufangLoop.moufang]

theorem assoc_inv_left_mul {x y z : Q} (h : Assoc x y z) : Assoc x⁻¹ (x * y) z := by
  unfold Assoc at h ⊢
  rw [MoufangLoop.inv_mul_cancel_left, h, MoufangLoop.inv_mul_cancel_left]

/-- Cyclic permutation of an associating triple: `Assoc x y z → Assoc y z x`. -/
theorem assoc_cycle {x y z : Q} (h : Assoc x y z) : Assoc y z x := by
  have h1 := assoc_inv_left_mul h
  have h2 := assoc_mul_left_shift h1
  rw [MoufangLoop.inv_mul_cancel_left] at h2
  exact assoc_inv_right h2 |> fun h3 => by simpa using h3

theorem assoc_cycle2 {x y z : Q} (h : Assoc x y z) : Assoc z x y :=
  assoc_cycle (assoc_cycle h)

theorem assoc_inv_mid {x y z : Q} (h : Assoc x y z) : Assoc x y⁻¹ z :=
  assoc_cycle2 (assoc_inv_left (assoc_cycle h))

theorem assoc_swap13 {x y z : Q} (h : Assoc x y z) : Assoc z y x := by
  have h1 := assoc_rev_inv h
  have h2 := assoc_inv_left (assoc_inv_mid (assoc_inv_right h1))
  simpa using h2

theorem assoc_swap12 {x y z : Q} (h : Assoc x y z) : Assoc y x z :=
  assoc_cycle (assoc_swap13 h)

theorem assoc_swap23 {x y z : Q} (h : Assoc x y z) : Assoc x z y :=
  assoc_cycle2 (assoc_swap13 h)

theorem assoc_one_left (y z : Q) : Assoc 1 y z := by simp [Assoc]
theorem assoc_one_mid (x z : Q) : Assoc x 1 z := by simp [Assoc]
theorem assoc_one_right (x y : Q) : Assoc x y 1 := by simp [Assoc]
theorem assoc_self_left (x y : Q) : Assoc x x y := left_alt x y
theorem assoc_self_right (x y : Q) : Assoc x y y := right_alt y x
theorem assoc_self_outer (x y : Q) : Assoc x y x := flexible x y

/-! ### Sets `S_{x,y}`, `H_x`, and `Nucleus Q` -/

/-- `S_{x,y} = {z : (xy)z = x(yz)}`. -/
def S_xy (x y : Q) : Set Q := {z | Assoc x y z}

/-- Bruck's adjoint subloop `H_x = {u : ∀ z, Assoc x u z}`. -/
def H_x (x : Q) : Set Q := {u | ∀ z, Assoc x u z}

/-- The nucleus `N(Q) = {n : ∀ x y, Assoc n x y}` (left, middle, right coincide by `assoc_cycle`). -/
def Nucleus (Q : Type*) [MoufangLoop Q] : Set Q := {n | ∀ x y : Q, Assoc n x y}

theorem mem_nucleus_iff {n : Q} :
    n ∈ Nucleus Q ↔ ∀ x y : Q, Assoc n x y ∧ Assoc x n y ∧ Assoc x y n := by
  constructor
  · intro hn x y
    exact ⟨hn x y, assoc_swap12 (hn x y), assoc_cycle (hn x y)⟩
  · intro h x y
    exact (h x y).1

theorem H_x_one_mem (x : Q) : (1 : Q) ∈ H_x x := fun z => assoc_one_mid x z

theorem H_x_self_mem (x : Q) : x ∈ H_x x := fun z => assoc_self_left x z

theorem H_x_inv_mem {x u : Q} (hu : u ∈ H_x x) : u⁻¹ ∈ H_x x :=
  fun z => assoc_inv_mid (hu z)

/-- Bruck's Lemma VII.4.3 proved unconditionally in 6 lines: `H_x` is closed under multiplication! -/
theorem H_x_mul_mem {a b c : Q} (hb : b ∈ H_x a) (hc : c ∈ H_x a) : b * c ∈ H_x a := by
  intro y
  apply assoc_swap12
  -- Need `Assoc (b * c) a y`, i.e., `((b * c) * a) * y = (b * c) * (a * y)`.
  set x := y * b⁻¹
  have hxb : x * b = y := inv_mul_cancel_right y b
  rw [← hxb]
  have h1 : (b * c) * a = b * (c * a) := assoc_cycle (hb c)
  have h2 : (c * a) * x = c * (a * x) := assoc_swap12 (hc x)
  have h3 : (a * x) * b = a * (x * b) := assoc_swap23 (hb x)
  calc ((b * c) * a) * (x * b)
      = (b * (c * a)) * (x * b) := by rw [h1]
    _ = (b * ((c * a) * x)) * b := MoufangLoop.moufang b (c * a) x
    _ = (b * (c * (a * x))) * b := by rw [h2]
    _ = (b * c) * ((a * x) * b) := (MoufangLoop.moufang b c (a * x)).symm
    _ = (b * c) * (a * (x * b)) := by rw [h3]

theorem nucleus_subset_H_x (x : Q) : Nucleus Q ⊆ H_x x :=
  fun _ hn z => assoc_swap12 (hn x z)

theorem nucleus_mul_mem {m n : Q} (hm : m ∈ Nucleus Q) (hn : n ∈ Nucleus Q) :
    m * n ∈ Nucleus Q := by
  intro x y
  exact assoc_swap12 (H_x_mul_mem (nucleus_subset_H_x x hm) (nucleus_subset_H_x x hn) y)

theorem nucleus_inv_mem {n : Q} (hn : n ∈ Nucleus Q) : n⁻¹ ∈ Nucleus Q :=
  fun x y => assoc_inv_left (hn x y)

theorem nucleus_one_mem : (1 : Q) ∈ Nucleus Q := fun x y => assoc_one_left x y

/-- If `u ∈ H_x`, then both `u` and `y * u` lie in `S_{x,y}`. -/
theorem H_x_subset_S_xy (x y : Q) : H_x x ⊆ S_xy x y :=
  fun _ hu => assoc_swap23 (hu y)

theorem mul_H_x_subset_S_xy {x y u : Q} (hu : u ∈ H_x x) : y * u ∈ S_xy x y := by
  apply assoc_cycle2
  unfold Assoc
  have h1 : ((y * y) * u) * x = (y * y) * (u * x) := assoc_swap12 (assoc_cycle (hu (y * y)))
  have h2 : (y * u) * x = y * (u * x) := assoc_swap12 (assoc_cycle (hu y))
  calc (y * (y * u)) * x
      = ((y * y) * u) * x := by rw [left_alt]
    _ = (y * y) * (u * x) := h1
    _ = y * (y * (u * x)) := left_alt y (u * x)
    _ = y * ((y * u) * x) := by rw [h2]

/-! ### Associativity probability and Lemma 1 (Half-size counting lemma) -/

/-- Classical cardinality of a subset `S : Set α` inside a `Fintype α`. -/
noncomputable def cardSet {α : Type*} [Fintype α] (S : Set α) : ℕ :=
  letI := Classical.decPred (· ∈ S)
  (Finset.univ.filter (· ∈ S)).card

theorem cardSet_eq_card_filter {α : Type*} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    cardSet S = (Finset.univ.filter (· ∈ S)).card := by
  unfold cardSet
  congr 1
  ext x
  simp

/-- The associativity probability `P(Q) = |{(x,y,z) : (xy)z = x(yz)}| / |Q|^3`. -/
noncomputable def assocProb (Q : Type*) [MoufangLoop Q] [Fintype Q] : ℚ :=
  letI := Classical.decPred (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)
  ((Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)).card : ℚ) /
    ((Fintype.card Q : ℚ) ^ 3)

/-- A Moufang loop is associative iff `∀ x y z, Assoc x y z`. -/
def IsAssociative (Q : Type*) [MoufangLoop Q] : Prop := ∀ x y z : Q, Assoc x y z

theorem cardSet_nucleus_le_half_H_x [Fintype Q]
    {x : Q} (hx : x ∉ Nucleus Q) :
    2 * cardSet (Nucleus Q) ≤ cardSet (H_x x) := by
  classical
  rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
  set Nset := Finset.univ.filter (· ∈ Nucleus Q)
  set Hset := Finset.univ.filter (· ∈ H_x x)
  have hNsub : Nset ⊆ Hset := by
    intro u hu
    simp only [Nset, Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact nucleus_subset_H_x x hu
  have hxNsub : Nset.image (x * ·) ⊆ Hset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    simp only [Nset, Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact H_x_mul_mem (H_x_self_mem x) (nucleus_subset_H_x x hu)
  have hdisj : Disjoint Nset (Nset.image (x * ·)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨u, hu, rfl⟩
    simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hu
    apply hx
    have : x = (x * u) * u⁻¹ := (MoufangLoop.mul_inv_cancel_right x u).symm
    rw [this]
    exact nucleus_mul_mem hv1 (nucleus_inv_mem hu)
  have hcard_img : (Nset.image (x * ·)).card = Nset.card :=
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have hunion : Nset ∪ Nset.image (x * ·) ⊆ Hset := Finset.union_subset hNsub hxNsub
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle
  omega

theorem cardSet_H_x_le_half_S_xy [Fintype Q]
    {x y : Q} (hy : y ∉ H_x x) :
    2 * cardSet (H_x x) ≤ cardSet (S_xy x y) := by
  classical
  rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
  set Hset := Finset.univ.filter (· ∈ H_x x)
  set Sset := Finset.univ.filter (· ∈ S_xy x y)
  have hHsub : Hset ⊆ Sset := by
    intro u hu
    simp only [Hset, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact H_x_subset_S_xy x y hu
  have hyHsub : Hset.image (y * ·) ⊆ Sset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    simp only [Hset, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact mul_H_x_subset_S_xy hu
  have hdisj : Disjoint Hset (Hset.image (y * ·)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨u, hu, rfl⟩
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hu
    apply hy
    have : y = (y * u) * u⁻¹ := (MoufangLoop.mul_inv_cancel_right y u).symm
    rw [this]
    exact H_x_mul_mem hv1 (H_x_inv_mem hu)
  have hcard_img : (Hset.image (y * ·)).card = Hset.card :=
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have hunion : Hset ∪ Hset.image (y * ·) ⊆ Sset := Finset.union_subset hHsub hyHsub
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle
  omega

/-- **Lemma 1 (Half-size counting lemma)**:
In a finite nonassociative Moufang loop `Q`, if every proper `S_{x,y}` has at most `|Q|/2`
elements, then `assocProb Q ≤ 43/64`. Moreover, equality forces `8 * |N(Q)| = |Q|`. -/
theorem half_size_counting [Fintype Q]
    (hnonassoc : ¬ IsAssociative Q)
    (hhalf : ∀ x y : Q, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) ≤ Fintype.card Q) :
    assocProb Q ≤ 43 / 64 ∧
      (assocProb Q = 43 / 64 → 8 * cardSet (Nucleus Q) = Fintype.card Q) := by
  classical
  set n := Fintype.card Q
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn_qpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  have hex_x : ∃ x : Q, x ∉ Nucleus Q := by
    by_contra h
    push Not at h
    exact hnonassoc (fun x y z => h x y z)
  rcases hex_x with ⟨x0, hx0⟩
  have hH_le : ∀ x : Q, x ∉ Nucleus Q → 4 * cardSet (H_x x) ≤ n := by
    intro x hx
    have hex_y : ∃ y : Q, y ∉ H_x x := by
      by_contra h
      push Not at h
      exact hx (fun y z => h y z)
    rcases hex_y with ⟨y, hy⟩
    have hS_ne : S_xy x y ≠ Set.univ := by
      intro hU
      apply hy
      intro z
      exact (Set.eq_univ_iff_forall.mp hU) z
    have h1 := cardSet_H_x_le_half_S_xy hy
    have h2 := hhalf x y hS_ne
    omega
  have hN_le : 8 * cardSet (Nucleus Q) ≤ n := by
    have h1 := cardSet_nucleus_le_half_H_x hx0
    have h2 := hH_le x0 hx0
    omega
  set bad := Finset.univ.filter (fun t : Q × Q × Q => ¬ Assoc t.1 t.2.1 t.2.2)
  set good := Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)
  have hprob_eq : assocProb Q = (good.card : ℚ) / (n : ℚ) ^ 3 := by
    unfold assocProb
    congr 2
  have hsum : good.card + bad.card = n ^ 3 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Q × Q × Q)))
      (p := fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)
    simpa [good, bad, Fintype.card_prod, pow_three, mul_assoc] using this
  have hbad_eq : bad.card =
      ∑ x : Q, ∑ y : Q, (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card := by
    have h1 : bad.card =
        ∑ t : Q × Q × Q, if ¬ Assoc t.1 t.2.1 t.2.2 then 1 else 0 := Finset.card_filter _ _
    rw [h1]
    simp_rw [Fintype.sum_prod_type]
    congr 1; ext x; congr 1; ext y
    exact (Finset.card_filter _ _).symm
  set Ncomp := Finset.univ.filter (fun x : Q => x ∉ Nucleus Q)
  have hbad_ge :
      ∑ x ∈ Ncomp, ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
        (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card ≤ bad.card := by
    rw [hbad_eq]
    calc ∑ x ∈ Ncomp, ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
            (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card
        ≤ ∑ x ∈ Ncomp, ∑ y : Q, (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card := by
          apply Finset.sum_le_sum
          intro x _
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ ∑ x : Q, ∑ y : Q, (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hinner : ∀ x ∈ Ncomp, ∀ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
      n ≤ 2 * (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card := by
    intro x _ y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hSne : S_xy x y ≠ Set.univ := by
      intro hU; apply hy; intro z; exact (Set.eq_univ_iff_forall.mp hU) z
    have hS := hhalf x y hSne
    rw [cardSet_eq_card_filter] at hS
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun z : Q => Assoc x y z)
    have hS' : (Finset.univ.filter (· ∈ S_xy x y)).card =
        (Finset.univ.filter (fun z : Q => Assoc x y z)).card := rfl
    rw [hS'] at hS
    simp only [Finset.card_univ] at hcomp
    omega
  have hmid : ∀ x ∈ Ncomp,
      3 * n ^ 2 ≤ 8 * ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
        (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card := by
    intro x hx
    have hx' : x ∉ Nucleus Q := (Finset.mem_filter.mp hx).2
    have hH := hH_le x hx'
    rw [cardSet_eq_card_filter] at hH
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun y : Q => y ∈ H_x x)
    simp only [Finset.card_univ] at hcomp
    have hy_card : 3 * n ≤ 4 * (Finset.univ.filter (fun y : Q => y ∉ H_x x)).card := by omega
    have hsum_y : (Finset.univ.filter (fun y : Q => y ∉ H_x x)).card * n ≤
        2 * ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
          (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card := by
      rw [Finset.mul_sum]
      calc (Finset.univ.filter (fun y : Q => y ∉ H_x x)).card * n
          = ∑ _y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x), n := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
              2 * (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card :=
            Finset.sum_le_sum (fun y hy => hinner x hx y hy)
    nlinarith
  have hsum_x : Ncomp.card * (3 * n ^ 2) ≤
      8 * ∑ x ∈ Ncomp, ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
        (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card := by
    rw [Finset.mul_sum]
    calc Ncomp.card * (3 * n ^ 2)
        = ∑ _x ∈ Ncomp, (3 * n ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Ncomp, 8 * ∑ y ∈ Finset.univ.filter (fun y : Q => y ∉ H_x x),
            (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card :=
          Finset.sum_le_sum hmid
  have hNcomp_add : cardSet (Nucleus Q) + Ncomp.card = n := by
    rw [cardSet_eq_card_filter]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun x : Q => x ∈ Nucleus Q)
    simpa [Ncomp] using hcomp
  have hNcomp_card : 7 * n ≤ 8 * Ncomp.card := by omega
  have h64_bad : 21 * n ^ 3 ≤ 64 * bad.card := by nlinarith
  have hle_nat : 64 * good.card ≤ 43 * n ^ 3 := by omega
  have hprob_le : assocProb Q ≤ 43 / 64 := by
    rw [hprob_eq, div_le_iff₀ (pow_pos hn_qpos 3)]
    have hcast : (64 : ℚ) * (good.card : ℚ) ≤ 43 * (n : ℚ) ^ 3 := by exact_mod_cast hle_nat
    linarith
  refine ⟨hprob_le, ?_⟩
  intro heq
  have heq_nat : 64 * good.card = 43 * n ^ 3 := by
    rw [hprob_eq, div_eq_iff (ne_of_gt (pow_pos hn_qpos 3))] at heq
    have hq : (64 : ℚ) * (good.card : ℚ) = 43 * (n : ℚ) ^ 3 := by linarith
    exact_mod_cast hq
  have hbad_eq_21 : 64 * bad.card = 21 * n ^ 3 := by omega
  by_contra hne
  have hN_lt : 8 * cardSet (Nucleus Q) < n := lt_of_le_of_ne hN_le hne
  have hNcomp_gt : 7 * n < 8 * Ncomp.card := by omega
  have hstrict : 21 * n ^ 3 < 64 * bad.card := by nlinarith
  omega

/-- Strict version of Lemma 1: if every proper `S_{x,y}` has size strictly less than `|Q|/2`,
then `assocProb Q < 43/64`. -/
theorem half_size_counting_strict [Fintype Q]
    (hnonassoc : ¬ IsAssociative Q)
    (hhalf : ∀ x y : Q, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) < Fintype.card Q) :
    assocProb Q < 43 / 64 := by
  classical
  set n := Fintype.card Q
  have hex_x : ∃ x : Q, x ∉ Nucleus Q := by
    by_contra h; push Not at h; exact hnonassoc (fun x y z => h x y z)
  rcases hex_x with ⟨x0, hx0⟩
  have hH_le : ∀ x : Q, x ∉ Nucleus Q → 4 * cardSet (H_x x) < n := by
    intro x hx
    have hex_y : ∃ y : Q, y ∉ H_x x := by
      by_contra h; push Not at h; exact hx (fun y z => h y z)
    rcases hex_y with ⟨y, hy⟩
    have hS_ne : S_xy x y ≠ Set.univ := by
      intro hU; apply hy; intro z; exact (Set.eq_univ_iff_forall.mp hU) z
    have h1 := cardSet_H_x_le_half_S_xy hy
    have h2 := hhalf x y hS_ne
    omega
  have hN_lt : 8 * cardSet (Nucleus Q) < n := by
    have h1 := cardSet_nucleus_le_half_H_x hx0
    have h2 := hH_le x0 hx0
    omega
  have hmain := half_size_counting hnonassoc (fun x y hne => le_of_lt (hhalf x y hne))
  exact lt_of_le_of_ne hmain.1 (fun heq => ne_of_lt hN_lt (hmain.2 heq))

/-! ### Section 1.2 & Section 6: Quotient monotonicity and equality lifting -/

/-- A surjective homomorphism of Moufang loops cannot decrease `assocProb`;
and equality forces every lift of an associating triple to associate, hence `π⁻¹(N(Q')) = N(Q)`. -/
theorem assocProb_le_of_surjective {Q' : Type*} [MoufangLoop Q'] [Fintype Q] [Fintype Q']
    (π : Q → Q')
    (hmul : ∀ a b, π (a * b) = π a * π b)
    (hsurj : Function.Surjective π) :
    assocProb Q ≤ assocProb Q' ∧
      (assocProb Q = assocProb Q' →
        (∀ x y z : Q, Assoc (π x) (π y) (π z) → Assoc x y z) ∧
        (∀ x : Q, π x ∈ Nucleus Q' ↔ x ∈ Nucleus Q)) := by
  classical
  have hone : π 1 = 1 := by
    have h : π 1 * π 1 = π 1 * 1 := by rw [← hmul, MoufangLoop.one_mul, MoufangLoop.mul_one]
    exact mul_left_cancel h
  set K := Finset.univ.filter (fun k : Q => π k = 1)
  have hK_pos : 0 < K.card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp [K, hone]
  have hfiber : ∀ q' : Q', (Finset.univ.filter (fun x : Q => π x = q')).card = K.card := by
    intro q'
    rcases hsurj q' with ⟨x0, rfl⟩
    have hbij : Finset.univ.filter (fun x : Q => π x = π x0) = K.image (x0 * ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, K]
      constructor
      · intro hy
        refine ⟨x0⁻¹ * y, ?_, mul_inv_cancel_left x0 y⟩
        have h1 := hmul x0 (x0⁻¹ * y)
        rw [mul_inv_cancel_left, hy] at h1
        exact mul_left_cancel (x := π x0) (by rw [MoufangLoop.mul_one]; exact h1.symm)
      · rintro ⟨k, hk, rfl⟩
        rw [hmul, hk, MoufangLoop.mul_one]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
  have hcard_Q : Fintype.card Q = K.card * Fintype.card Q' := by
    have h' : (∑ b : Q', (Finset.univ.filter (fun a : Q => π a = b)).card) =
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
  set goodQ := Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)
  set goodQ' := Finset.univ.filter (fun t : Q' × Q' × Q' => Assoc t.1 t.2.1 t.2.2)
  have hprobQ : assocProb Q = (goodQ.card : ℚ) / (Fintype.card Q : ℚ) ^ 3 := by
    unfold assocProb; congr 2
  have hprobQ' : assocProb Q' = (goodQ'.card : ℚ) / (Fintype.card Q' : ℚ) ^ 3 := by
    unfold assocProb; congr 2
  set pi3 : Q × Q × Q → Q' × Q' × Q' := fun t => (π t.1, π t.2.1, π t.2.2)
  have hmap : ∀ t ∈ goodQ, pi3 t ∈ goodQ' := by
    intro t ht
    have ht' : Assoc t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := congrArg π ht'
    simpa [Assoc, pi3, hmul] using this
  have hfib_triple : ∀ t' : Q' × Q' × Q',
      (Finset.univ.filter (fun t : Q × Q × Q => pi3 t = t')).card = K.card ^ 3 := by
    intro ⟨a, b, c⟩
    have hprod : Finset.univ.filter (fun t : Q × Q × Q => pi3 t = (a, b, c)) =
        (Finset.univ.filter (fun x => π x = a)) ×ˢ
        ((Finset.univ.filter (fun y => π y = b)) ×ˢ
         (Finset.univ.filter (fun z => π z = c))) := by
      ext ⟨x, y, z⟩
      simp [pi3, Prod.mk.injEq]
    rw [hprod, Finset.card_product, Finset.card_product, hfiber a, hfiber b, hfiber c]
    ring
  have hgood_decomp : goodQ.card =
      ∑ t' ∈ goodQ', (goodQ.filter (fun t => pi3 t = t')).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ht; exact ⟨pi3 t, hmap t ht, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hfib_le : ∀ t' ∈ goodQ',
      (goodQ.filter (fun t => pi3 t = t')).card ≤ K.card ^ 3 := by
    intro t' _
    rw [← hfib_triple t']
    apply Finset.card_le_card
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2
  have hcard_le : goodQ.card ≤ goodQ'.card * K.card ^ 3 := by
    rw [hgood_decomp]
    calc ∑ t' ∈ goodQ', (goodQ.filter (fun t => pi3 t = t')).card
        ≤ ∑ _t' ∈ goodQ', K.card ^ 3 := Finset.sum_le_sum hfib_le
      _ = goodQ'.card * K.card ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
  have hQ'_pos : 0 < Fintype.card Q' := Fintype.card_pos_iff.mpr ⟨1⟩
  have hprob_le : assocProb Q ≤ assocProb Q' := by
    rw [hprobQ, hprobQ']
    have hK3 : (0 : ℚ) < (K.card : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hK_pos) 3
    have hQ'3 : (0 : ℚ) < (Fintype.card Q' : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hQ'_pos) 3
    have hQ3 : (Fintype.card Q : ℚ) ^ 3 = (K.card : ℚ) ^ 3 * (Fintype.card Q' : ℚ) ^ 3 := by
      rw [hcard_Q]; push_cast; ring
    rw [hQ3, div_le_div_iff₀ (mul_pos hK3 hQ'3) hQ'3]
    have hcast : (goodQ.card : ℚ) ≤ (goodQ'.card : ℚ) * (K.card : ℚ) ^ 3 := by
      exact_mod_cast hcard_le
    nlinarith
  refine ⟨hprob_le, ?_⟩
  intro heq
  have hcard_eq : goodQ.card = goodQ'.card * K.card ^ 3 := by
    rw [hprobQ, hprobQ'] at heq
    have hK3 : (0 : ℚ) < (K.card : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hK_pos) 3
    have hQ'3 : (0 : ℚ) < (Fintype.card Q' : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hQ'_pos) 3
    have hQ3 : (Fintype.card Q : ℚ) ^ 3 = (K.card : ℚ) ^ 3 * (Fintype.card Q' : ℚ) ^ 3 := by
      rw [hcard_Q]; push_cast; ring
    rw [hQ3, div_eq_div_iff (ne_of_gt (mul_pos hK3 hQ'3)) (ne_of_gt hQ'3)] at heq
    have hq : (goodQ.card : ℚ) = (goodQ'.card : ℚ) * (K.card : ℚ) ^ 3 := by nlinarith
    exact_mod_cast hq
  have hfib_eq : ∀ t' ∈ goodQ', (goodQ.filter (fun t => pi3 t = t')).card = K.card ^ 3 := by
    have hsum_eq : ∑ t' ∈ goodQ', (goodQ.filter (fun t => pi3 t = t')).card =
        ∑ _t' ∈ goodQ', K.card ^ 3 := by
      rw [← hgood_decomp, hcard_eq, Finset.sum_const, smul_eq_mul]
    intro t' ht'
    exact (Finset.sum_eq_sum_iff_of_le hfib_le).mp hsum_eq t' ht'
  have hlift : ∀ x y z : Q, Assoc (π x) (π y) (π z) → Assoc x y z := by
    intro x y z hass
    have ht' : (π x, π y, π z) ∈ goodQ' := by simp [goodQ', hass]
    have hsub : goodQ.filter (fun t => pi3 t = (π x, π y, π z)) ⊆
        Finset.univ.filter (fun t => pi3 t = (π x, π y, π z)) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
    have hceq : (goodQ.filter (fun t => pi3 t = (π x, π y, π z))).card =
        (Finset.univ.filter (fun t => pi3 t = (π x, π y, π z))).card := by
      rw [hfib_eq _ ht', hfib_triple]
    have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hceq.symm)
    have hmem : (x, y, z) ∈ Finset.univ.filter (fun t => pi3 t = (π x, π y, π z)) := by
      simp [pi3]
    rw [← hset_eq] at hmem
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
  refine ⟨hlift, ?_⟩
  intro x
  constructor
  · intro hx y z
    exact hlift x y z (hx (π y) (π z))
  · intro hx y' z'
    rcases hsurj y' with ⟨y, rfl⟩
    rcases hsurj z' with ⟨z, rfl⟩
    have := congrArg π (hx y z)
    simpa [Assoc, hmul] using this

end BasicIdentities

end MoufangAssoc
