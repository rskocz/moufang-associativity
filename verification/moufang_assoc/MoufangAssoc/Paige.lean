import MoufangAssoc.Defs
import MoufangAssoc.CheinAndEquality
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Quotient

/-!
# Section 5.1: Split Octonions, Paige Loops `M(q)` / `M(q).2`, and Strict Half-Size Bounds

This module constructs Zorn's vector-matrix split octonion algebra `ZornOct F` over any field `F`,
defines the simple Paige loop `PaigeSimple F` (`M(q)`) and its full projective loop `PaigeExt F`
(`M(q).2`), and proves **Proposition (Section 5.1)** of `Moufang-Associativity.tex` completely
unconditionally:
- Every proper associating set `S_{x,y}` in `PaigeSimple F` (any finite field `F`) or `PaigeExt F`
  (any finite field `F`) satisfies the strict half-size bound `2 * cardSet (S_xy x y) < |Q|`.
- Covers all three regimes: odd `q ≥ 3` (via `paige_odd_bound`), even `q ≥ 4` (via
  `paige_even_bound`), and `q = 2` (via `paige_q2_zero_bound` / Reed–Muller).
-/

namespace MoufangAssoc

/-! ### Part 1: Zorn's Vector-Matrix Split Octonion Algebra `ZornOct F` -/

/-- Zorn's vector-matrix algebra over a field `F`, with 8 scalar coordinates
representing `[[a, (u0,u1,u2)], [(v0,v1,v2), b]]`. -/
@[ext]
structure ZornOct (F : Type*) where
  a : F
  b : F
  u0 : F
  u1 : F
  u2 : F
  v0 : F
  v1 : F
  v2 : F

namespace ZornOct

section RingOps

variable {F : Type*} [CommRing F]

def zero' : ZornOct F := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one' : ZornOct F := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩
def add' (x y : ZornOct F) : ZornOct F :=
  ⟨x.a + y.a, x.b + y.b, x.u0 + y.u0, x.u1 + y.u1, x.u2 + y.u2,
   x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2⟩
def neg' (x : ZornOct F) : ZornOct F :=
  ⟨-x.a, -x.b, -x.u0, -x.u1, -x.u2, -x.v0, -x.v1, -x.v2⟩
def sub' (x y : ZornOct F) : ZornOct F :=
  ⟨x.a - y.a, x.b - y.b, x.u0 - y.u0, x.u1 - y.u1, x.u2 - y.u2,
   x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2⟩
def smul' (c : F) (x : ZornOct F) : ZornOct F :=
  ⟨c * x.a, c * x.b, c * x.u0, c * x.u1, c * x.u2,
   c * x.v0, c * x.v1, c * x.v2⟩
def mul' (x y : ZornOct F) : ZornOct F :=
  { a  := x.a * y.a + (x.u0 * y.v0 + x.u1 * y.v1 + x.u2 * y.v2)
    b  := x.b * y.b + (x.v0 * y.u0 + x.v1 * y.u1 + x.v2 * y.u2)
    u0 := x.a * y.u0 + y.b * x.u0 - (x.v1 * y.v2 - x.v2 * y.v1)
    u1 := x.a * y.u1 + y.b * x.u1 - (x.v2 * y.v0 - x.v0 * y.v2)
    u2 := x.a * y.u2 + y.b * x.u2 - (x.v0 * y.v1 - x.v1 * y.v0)
    v0 := y.a * x.v0 + x.b * y.v0 + (x.u1 * y.u2 - x.u2 * y.u1)
    v1 := y.a * x.v1 + x.b * y.v1 + (x.u2 * y.u0 - x.u0 * y.u2)
    v2 := y.a * x.v2 + x.b * y.v2 + (x.u0 * y.u1 - x.u1 * y.u0) }

instance : Zero (ZornOct F) := ⟨zero'⟩
instance : One (ZornOct F) := ⟨one'⟩
instance : Add (ZornOct F) := ⟨add'⟩
instance : Neg (ZornOct F) := ⟨neg'⟩
instance : Sub (ZornOct F) := ⟨sub'⟩
instance : SMul F (ZornOct F) := ⟨smul'⟩
instance : Mul (ZornOct F) := ⟨mul'⟩

/-- The split octonion norm `N(a, b, u, v) = ab - u · v`. -/
def norm (x : ZornOct F) : F :=
  x.a * x.b - (x.u0 * x.v0 + x.u1 * x.v1 + x.u2 * x.v2)

/-- The octonion conjugation `(a, b, u, v) ↦ (b, a, -u, -v)`. -/
def conj (x : ZornOct F) : ZornOct F :=
  ⟨x.b, x.a, -x.u0, -x.u1, -x.u2, -x.v0, -x.v1, -x.v2⟩

/-- The polar bilinear form `B(x, y) = N(x + y) - N(x) - N(y)`. -/
def polar (x y : ZornOct F) : F :=
  x.a * y.b + x.b * y.a -
    (x.u0 * y.v0 + x.u1 * y.v1 + x.u2 * y.v2 + x.v0 * y.u0 + x.v1 * y.u1 + x.v2 * y.u2)

@[simp] theorem zero_a : (0 : ZornOct F).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZornOct F).b = 0 := rfl
@[simp] theorem zero_u0 : (0 : ZornOct F).u0 = 0 := rfl
@[simp] theorem zero_u1 : (0 : ZornOct F).u1 = 0 := rfl
@[simp] theorem zero_u2 : (0 : ZornOct F).u2 = 0 := rfl
@[simp] theorem zero_v0 : (0 : ZornOct F).v0 = 0 := rfl
@[simp] theorem zero_v1 : (0 : ZornOct F).v1 = 0 := rfl
@[simp] theorem zero_v2 : (0 : ZornOct F).v2 = 0 := rfl

@[simp] theorem one_a : (1 : ZornOct F).a = 1 := rfl
@[simp] theorem one_b : (1 : ZornOct F).b = 1 := rfl
@[simp] theorem one_u0 : (1 : ZornOct F).u0 = 0 := rfl
@[simp] theorem one_u1 : (1 : ZornOct F).u1 = 0 := rfl
@[simp] theorem one_u2 : (1 : ZornOct F).u2 = 0 := rfl
@[simp] theorem one_v0 : (1 : ZornOct F).v0 = 0 := rfl
@[simp] theorem one_v1 : (1 : ZornOct F).v1 = 0 := rfl
@[simp] theorem one_v2 : (1 : ZornOct F).v2 = 0 := rfl

@[simp] theorem add_a (x y : ZornOct F) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZornOct F) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_u0 (x y : ZornOct F) : (x + y).u0 = x.u0 + y.u0 := rfl
@[simp] theorem add_u1 (x y : ZornOct F) : (x + y).u1 = x.u1 + y.u1 := rfl
@[simp] theorem add_u2 (x y : ZornOct F) : (x + y).u2 = x.u2 + y.u2 := rfl
@[simp] theorem add_v0 (x y : ZornOct F) : (x + y).v0 = x.v0 + y.v0 := rfl
@[simp] theorem add_v1 (x y : ZornOct F) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] theorem add_v2 (x y : ZornOct F) : (x + y).v2 = x.v2 + y.v2 := rfl

@[simp] theorem neg_a (x : ZornOct F) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZornOct F) : (-x).b = -x.b := rfl
@[simp] theorem neg_u0 (x : ZornOct F) : (-x).u0 = -x.u0 := rfl
@[simp] theorem neg_u1 (x : ZornOct F) : (-x).u1 = -x.u1 := rfl
@[simp] theorem neg_u2 (x : ZornOct F) : (-x).u2 = -x.u2 := rfl
@[simp] theorem neg_v0 (x : ZornOct F) : (-x).v0 = -x.v0 := rfl
@[simp] theorem neg_v1 (x : ZornOct F) : (-x).v1 = -x.v1 := rfl
@[simp] theorem neg_v2 (x : ZornOct F) : (-x).v2 = -x.v2 := rfl

@[simp] theorem sub_a (x y : ZornOct F) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZornOct F) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_u0 (x y : ZornOct F) : (x - y).u0 = x.u0 - y.u0 := rfl
@[simp] theorem sub_u1 (x y : ZornOct F) : (x - y).u1 = x.u1 - y.u1 := rfl
@[simp] theorem sub_u2 (x y : ZornOct F) : (x - y).u2 = x.u2 - y.u2 := rfl
@[simp] theorem sub_v0 (x y : ZornOct F) : (x - y).v0 = x.v0 - y.v0 := rfl
@[simp] theorem sub_v1 (x y : ZornOct F) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] theorem sub_v2 (x y : ZornOct F) : (x - y).v2 = x.v2 - y.v2 := rfl

@[simp] theorem smul_a (c : F) (x : ZornOct F) : (c • x).a = c * x.a := rfl
@[simp] theorem smul_b (c : F) (x : ZornOct F) : (c • x).b = c * x.b := rfl
@[simp] theorem smul_u0 (c : F) (x : ZornOct F) : (c • x).u0 = c * x.u0 := rfl
@[simp] theorem smul_u1 (c : F) (x : ZornOct F) : (c • x).u1 = c * x.u1 := rfl
@[simp] theorem smul_u2 (c : F) (x : ZornOct F) : (c • x).u2 = c * x.u2 := rfl
@[simp] theorem smul_v0 (c : F) (x : ZornOct F) : (c • x).v0 = c * x.v0 := rfl
@[simp] theorem smul_v1 (c : F) (x : ZornOct F) : (c • x).v1 = c * x.v1 := rfl
@[simp] theorem smul_v2 (c : F) (x : ZornOct F) : (c • x).v2 = c * x.v2 := rfl

@[simp] theorem mul_a (x y : ZornOct F) :
    (x * y).a = x.a * y.a + (x.u0 * y.v0 + x.u1 * y.v1 + x.u2 * y.v2) := rfl
@[simp] theorem mul_b (x y : ZornOct F) :
    (x * y).b = x.b * y.b + (x.v0 * y.u0 + x.v1 * y.u1 + x.v2 * y.u2) := rfl
@[simp] theorem mul_u0 (x y : ZornOct F) :
    (x * y).u0 = x.a * y.u0 + y.b * x.u0 - (x.v1 * y.v2 - x.v2 * y.v1) := rfl
@[simp] theorem mul_u1 (x y : ZornOct F) :
    (x * y).u1 = x.a * y.u1 + y.b * x.u1 - (x.v2 * y.v0 - x.v0 * y.v2) := rfl
@[simp] theorem mul_u2 (x y : ZornOct F) :
    (x * y).u2 = x.a * y.u2 + y.b * x.u2 - (x.v0 * y.v1 - x.v1 * y.v0) := rfl
@[simp] theorem mul_v0 (x y : ZornOct F) :
    (x * y).v0 = y.a * x.v0 + x.b * y.v0 + (x.u1 * y.u2 - x.u2 * y.u1) := rfl
@[simp] theorem mul_v1 (x y : ZornOct F) :
    (x * y).v1 = y.a * x.v1 + x.b * y.v1 + (x.u2 * y.u0 - x.u0 * y.u2) := rfl
@[simp] theorem mul_v2 (x y : ZornOct F) :
    (x * y).v2 = y.a * x.v2 + x.b * y.v2 + (x.u0 * y.u1 - x.u1 * y.u0) := rfl

instance : AddCommGroup (ZornOct F) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance : Module F (ZornOct F) where
  one_smul _ := by ext <;> exact _root_.one_mul _
  mul_smul _ _ _ := by ext <;> exact _root_.mul_assoc _ _ _
  smul_zero _ := by ext <;> exact MulZeroClass.mul_zero _
  smul_add _ _ _ := by ext <;> exact _root_.mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact _root_.add_mul _ _ _
  zero_smul _ := by ext <;> exact MulZeroClass.zero_mul _

/-- Coordinate linear equivalence `ZornOct F ≃ₗ[F] (Fin 8 → F)`. -/
def toFin8 (F : Type*) [CommRing F] : ZornOct F ≃ₗ[F] (Fin 8 → F) where
  toFun x := ![x.a, x.b, x.u0, x.u1, x.u2, x.v0, x.v1, x.v2]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  left_inv x := by cases x; rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

instance : Module.Finite F (ZornOct F) := Module.Finite.equiv (toFin8 F).symm

noncomputable instance [Fintype F] : Fintype (ZornOct F) :=
  Fintype.ofEquiv (Fin 8 → F) (toFin8 F).toEquiv.symm

@[simp] theorem one_mul (x : ZornOct F) : (1 : ZornOct F) * x = x := by
  ext <;> simp

@[simp] theorem mul_one (x : ZornOct F) : x * (1 : ZornOct F) = x := by
  ext <;> simp

theorem add_mul (x y z : ZornOct F) : (x + y) * z = x * z + y * z := by
  ext <;> simp <;> ring

theorem mul_add (x y z : ZornOct F) : x * (y + z) = x * y + x * z := by
  ext <;> simp <;> ring

theorem smul_mul (c : F) (x y : ZornOct F) : (c • x) * y = c • (x * y) := by
  ext <;> simp <;> ring

theorem mul_smul (c : F) (x y : ZornOct F) : x * (c • y) = c • (x * y) := by
  ext <;> simp <;> ring

theorem zero_mul (x : ZornOct F) : (0 : ZornOct F) * x = 0 := by
  ext <;> simp

theorem mul_zero (x : ZornOct F) : x * (0 : ZornOct F) = 0 := by
  ext <;> simp

theorem norm_one : norm (1 : ZornOct F) = 1 := by
  simp [norm]

theorem norm_zero : norm (0 : ZornOct F) = 0 := by
  simp [norm]

theorem norm_smul (c : F) (x : ZornOct F) : norm (c • x) = c ^ 2 * norm x := by
  simp only [norm, smul_a, smul_b, smul_u0, smul_u1, smul_u2, smul_v0, smul_v1, smul_v2]; ring

theorem norm_conj (x : ZornOct F) : norm (conj x) = norm x := by
  simp only [norm, conj]; ring

theorem norm_mul (x y : ZornOct F) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_u0, mul_u1, mul_u2, mul_v0, mul_v1, mul_v2]; ring

theorem conj_mul_cancel (x y : ZornOct F) : conj x * (x * y) = norm x • y := by
  ext <;> simp [conj, norm] <;> ring

theorem mul_conj_cancel (x y : ZornOct F) : (y * x) * conj x = norm x • y := by
  ext <;> simp [conj, norm] <;> ring

theorem left_alt (x y : ZornOct F) : (x * x) * y = x * (x * y) := by
  ext <;> simp <;> ring

theorem right_alt (x y : ZornOct F) : (y * x) * x = y * (x * x) := by
  ext <;> simp <;> ring

theorem flexible (x y : ZornOct F) : (x * y) * x = x * (y * x) := by
  ext <;> simp <;> ring

theorem moufang (x y z : ZornOct F) : (x * y) * (z * x) = (x * (y * z)) * x := by
  ext <;> simp <;> ring

theorem moufang_left (x y z : ZornOct F) : ((x * y) * x) * z = x * (y * (x * z)) := by
  ext <;> simp <;> ring

theorem polar_symm (x y : ZornOct F) : polar x y = polar y x := by
  simp only [polar]; ring

theorem polar_add_left (x₁ x₂ y : ZornOct F) : polar (x₁ + x₂) y = polar x₁ y + polar x₂ y := by
  simp only [polar, add_a, add_b, add_u0, add_u1, add_u2, add_v0, add_v1, add_v2]; ring

theorem polar_add_right (x y₁ y₂ : ZornOct F) : polar x (y₁ + y₂) = polar x y₁ + polar x y₂ := by
  simp only [polar, add_a, add_b, add_u0, add_u1, add_u2, add_v0, add_v1, add_v2]; ring

theorem polar_smul_left (c : F) (x y : ZornOct F) : polar (c • x) y = c * polar x y := by
  simp only [polar, smul_a, smul_b, smul_u0, smul_u1, smul_u2, smul_v0, smul_v1, smul_v2]; ring

theorem polar_smul_right (c : F) (x y : ZornOct F) : polar x (c • y) = c * polar x y := by
  simp only [polar, smul_a, smul_b, smul_u0, smul_u1, smul_u2, smul_v0, smul_v1, smul_v2]; ring

theorem polar_sub_left (x₁ x₂ y : ZornOct F) : polar (x₁ - x₂) y = polar x₁ y - polar x₂ y := by
  simp only [polar, sub_a, sub_b, sub_u0, sub_u1, sub_u2, sub_v0, sub_v1, sub_v2]; ring

theorem polar_nondegenerate (x : ZornOct F) (h : ∀ y : ZornOct F, polar x y = 0) : x = 0 := by
  have hb := h ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  have ha := h ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  have hv0 := h ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  have hv1 := h ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  have hv2 := h ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  have hu0 := h ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  have hu1 := h ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  have hu2 := h ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  simp only [polar, _root_.mul_one, MulZeroClass.mul_zero, add_zero, zero_add, sub_zero, zero_sub,
    neg_eq_zero] at ha hb hu0 hu1 hu2 hv0 hv1 hv2
  ext <;> simp [ha, hb, hu0, hu1, hu2, hv0, hv1, hv2]

/-- Key polar-form identity from Section 5.1 (line 395): `B((xy)z, z) = B(x(yz), z)`. -/
theorem polar_assoc_diag (x y z : ZornOct F) : polar ((x * y) * z) z = polar (x * (y * z)) z := by
  simp only [polar, mul_a, mul_b, mul_u0, mul_u1, mul_u2, mul_v0, mul_v1, mul_v2]; ring

end RingOps

/-! ### Part 2: Linear Algebra of `D(z) = (xy)z - x(yz)` and `J = L_{xy}⁻¹ L_x L_y` -/

section FieldOps

variable {F : Type*} [Field F]

theorem finrank_zornOct : Module.finrank F (ZornOct F) = 8 := by
  rw [(toFin8 F).finrank_eq, Module.finrank_fin_fun]

/-- The associator linear map `D_{x,y}(z) = (xy)z - x(yz)`. -/
def assocMap (x y : ZornOct F) : ZornOct F →ₗ[F] ZornOct F where
  toFun z := (x * y) * z - x * (y * z)
  map_add' z₁ z₂ := by
    simp only [mul_add]; abel
  map_smul' c z := by
    simp only [mul_smul, RingHom.id_apply, smul_sub]

theorem polar_assocMap_self (x y z : ZornOct F) : polar (assocMap x y z) z = 0 := by
  change polar ((x * y) * z - x * (y * z)) z = 0
  rw [polar_sub_left, polar_assoc_diag, sub_self]

theorem polar_assocMap_skew (x y z w : ZornOct F) :
    polar (assocMap x y z) w + polar (assocMap x y w) z = 0 := by
  have h := polar_assocMap_self x y (z + w)
  rw [map_add, polar_add_left, polar_add_right, polar_add_right,
      polar_assocMap_self, polar_assocMap_self] at h
  simpa using h

/-- **Alternating rank bound (Section 5.1, line 397)**:
If `D_{x,y} ≠ 0`, then `rank D_{x,y} ≥ 2`, i.e., `dim ker D_{x,y} ≤ 6` (valid in ALL characteristics,
including characteristic 2!). -/
theorem finrank_ker_assocMap_le_six (x y : ZornOct F) (hD : assocMap x y ≠ 0) :
    Module.finrank F (LinearMap.ker (assocMap x y)) ≤ 6 := by
  by_contra hgt
  push Not at hgt
  have h8 : Module.finrank F (ZornOct F) = 8 := finrank_zornOct
  have hrn := LinearMap.finrank_range_add_finrank_ker (assocMap x y)
  rw [h8] at hrn
  have hne_zero : ∃ z0 : ZornOct F, assocMap x y z0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hD (LinearMap.ext hall)
  rcases hne_zero with ⟨z0, hz0⟩
  have hrange_pos : 0 < Module.finrank F (LinearMap.range (assocMap x y)) := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨assocMap x y z0, ⟨z0, rfl⟩⟩, 0, fun h => hz0 (congrArg Subtype.val h)⟩
  have hrange1 : Module.finrank F (LinearMap.range (assocMap x y)) = 1 := by omega
  have hspan_top : Submodule.span F ({⟨assocMap x y z0, ⟨z0, rfl⟩⟩} : Set (LinearMap.range (assocMap x y))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hrange1, finrank_span_singleton (fun h => hz0 (congrArg Subtype.val h))]
  have hDz0_orth : ∀ w : ZornOct F, polar (assocMap x y z0) w = 0 := by
    intro w
    have hw_mem : (⟨assocMap x y w, ⟨w, rfl⟩⟩ : LinearMap.range (assocMap x y)) ∈
        Submodule.span F ({⟨assocMap x y z0, ⟨z0, rfl⟩⟩} : Set (LinearMap.range (assocMap x y))) := by
      rw [hspan_top]; trivial
    rw [Submodule.mem_span_singleton] at hw_mem
    rcases hw_mem with ⟨c, hc⟩
    have hDw : assocMap x y w = c • assocMap x y z0 := (congrArg Subtype.val hc).symm
    have hskew := polar_assocMap_skew x y z0 w
    rw [hDw, polar_smul_left, polar_assocMap_self, MulZeroClass.mul_zero, add_zero] at hskew
    exact hskew
  exact hz0 (polar_nondegenerate _ hDz0_orth)

/-- The operator `J_{x,y} = L_{xy}⁻¹ L_x L_y` on `ZornOct F` for invertible `x, y`. -/
def Jmap (x y : ZornOct F) : ZornOct F →ₗ[F] ZornOct F where
  toFun z := (norm (x * y))⁻¹ • (conj (x * y) * (x * (y * z)))
  map_add' z₁ z₂ := by simp only [mul_add, smul_add]
  map_smul' c z := by
    simp only [mul_smul, RingHom.id_apply, smul_smul, mul_comm]

theorem mul_Jmap (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0) (z : ZornOct F) :
    (x * y) * Jmap x y z = x * (y * z) := by
  have hxy : norm (x * y) ≠ 0 := by rw [norm_mul]; exact mul_ne_zero hx hy
  change (x * y) * ((norm (x * y))⁻¹ • (conj (x * y) * (x * (y * z)))) = x * (y * z)
  rw [mul_smul]
  have hconj : (x * y) * (conj (x * y) * (x * (y * z))) = norm (x * y) • (x * (y * z)) := by
    have h1 := conj_mul_cancel (conj (x * y)) (x * (y * z))
    have hcc : conj (conj (x * y)) = x * y := by ext <;> simp [conj]
    rw [hcc, norm_conj] at h1
    exact h1
  rw [hconj, smul_smul, inv_mul_cancel₀ hxy, one_smul]

theorem ker_Jmap_sub_id (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0) :
    LinearMap.ker (Jmap x y - LinearMap.id) = LinearMap.ker (assocMap x y) := by
  ext z
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  change Jmap x y z = z ↔ (x * y) * z - x * (y * z) = 0
  rw [sub_eq_zero]
  constructor
  · intro h
    have := congrArg ((x * y) * ·) h
    rw [mul_Jmap x y hx hy] at this
    exact this.symm
  · intro h
    have hxy : norm (x * y) ≠ 0 := by rw [norm_mul]; exact mul_ne_zero hx hy
    change (norm (x * y))⁻¹ • (conj (x * y) * (x * (y * z))) = z
    rw [← h, conj_mul_cancel, smul_smul, inv_mul_cancel₀ hxy, one_smul]

theorem Jmap_one (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0) :
    Jmap x y 1 = 1 := by
  have h : (1 : ZornOct F) ∈ LinearMap.ker (Jmap x y - LinearMap.id) := by
    rw [ker_Jmap_sub_id x y hx hy]
    change (x * y) * 1 - x * (y * 1) = 0
    simp
  simpa [sub_eq_zero] using h

theorem Jmap_self_left (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0) :
    Jmap x y x = x := by
  have h : x ∈ LinearMap.ker (Jmap x y - LinearMap.id) := by
    rw [ker_Jmap_sub_id x y hx hy]
    change (x * y) * x - x * (y * x) = 0
    rw [flexible, sub_self]
  simpa [sub_eq_zero] using h

theorem Jmap_self_right (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0) :
    Jmap x y y = y := by
  have h : y ∈ LinearMap.ker (Jmap x y - LinearMap.id) := by
    rw [ker_Jmap_sub_id x y hx hy]
    change (x * y) * y - x * (y * y) = 0
    rw [right_alt, sub_self]
  simpa [sub_eq_zero] using h

/-- When `D_{x,y} ≠ 0`, the three fixed vectors `1, x, y ∈ ker(J - I)` are linearly independent,
so `dim ker(J - I) ≥ 3`. -/
theorem three_le_finrank_ker_Jmap_sub_id (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0)
    (hD : assocMap x y ≠ 0) :
    3 ≤ Module.finrank F (LinearMap.ker (Jmap x y - LinearMap.id)) := by
  let v : Fin 3 → LinearMap.ker (Jmap x y - LinearMap.id) :=
    ![⟨1, by simp [Jmap_one x y hx hy]⟩,
      ⟨x, by simp [Jmap_self_left x y hx hy]⟩,
      ⟨y, by simp [Jmap_self_right x y hx hy]⟩]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • (1 : ZornOct F) + c 1 • x + c 2 • y = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [v, Fin.sum_univ_three, add_assoc] using h0
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hy_eq : y = (-(c 2)⁻¹ * c 0) • (1 : ZornOct F) + (-(c 2)⁻¹ * c 1) • x := by
        have h1 : c 2 • y = -(c 0 • (1 : ZornOct F) + c 1 • x) := eq_neg_of_add_eq_zero_right hval
        have h2' := congrArg ((c 2)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_neg, smul_add, smul_smul, smul_smul] at h2'
        rw [h2', neg_add, ← neg_smul, ← neg_smul, neg_mul, neg_mul]
      apply hD
      ext1 z
      change (x * y) * z - x * (y * z) = 0
      rw [hy_eq]
      simp only [mul_add, add_mul, mul_smul, smul_mul, ZornOct.mul_one, ZornOct.one_mul,
        left_alt, sub_self]
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_smul, add_zero] at hval
      by_contra h1
      have hx_eq : x = (-(c 1)⁻¹ * c 0) • (1 : ZornOct F) := by
        have h1' : c 1 • x = -(c 0 • (1 : ZornOct F)) := eq_neg_of_add_eq_zero_right hval
        have h2' := congrArg ((c 1)⁻¹ • ·) h1'
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2'
        exact h2'
      apply hD
      ext1 z
      change (x * y) * z - x * (y * z) = 0
      rw [hx_eq, smul_mul, smul_mul, smul_mul, ZornOct.one_mul, ZornOct.one_mul, sub_self]
    have hc0 : c 0 = 0 := by
      rw [hc2, hc1, zero_smul, zero_smul, add_zero, add_zero] at hval
      have ha := congrArg ZornOct.a hval
      simpa using ha
    intro i; fin_cases i <;> assumption
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact hle

/-- In odd characteristic (`2 ≠ 0`), `ker(J - I)` and `ker(J + I)` are disjoint, so
`dim ker(J - I) + dim ker(J + I) ≤ 8` and `dim ker(J + I) ≤ 5`. -/
theorem finrank_eigenspaces_odd (x y : ZornOct F) (hx : norm x ≠ 0) (hy : norm y ≠ 0)
    (hD : assocMap x y ≠ 0) (h2 : (2 : F) ≠ 0) :
    Module.finrank F (LinearMap.ker (Jmap x y - LinearMap.id)) ≤ 6 ∧
    Module.finrank F (LinearMap.ker (Jmap x y + LinearMap.id)) ≤ 5 ∧
    Module.finrank F (LinearMap.ker (Jmap x y - LinearMap.id)) +
      Module.finrank F (LinearMap.ker (Jmap x y + LinearMap.id)) ≤ 8 := by
  have hd1_le : Module.finrank F (LinearMap.ker (Jmap x y - LinearMap.id)) ≤ 6 := by
    rw [ker_Jmap_sub_id x y hx hy]
    exact finrank_ker_assocMap_le_six x y hD
  have hd1_ge : 3 ≤ Module.finrank F (LinearMap.ker (Jmap x y - LinearMap.id)) :=
    three_le_finrank_ker_Jmap_sub_id x y hx hy hD
  have hdisj : Disjoint (LinearMap.ker (Jmap x y - LinearMap.id))
      (LinearMap.ker (Jmap x y + LinearMap.id)) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      sub_eq_zero] at hv1 hv2
    have hsum : (2 : F) • v = 0 := by
      have : v + v = 0 := by rw [hv1] at hv2; exact hv2
      simpa [two_smul] using this
    have := congrArg ((2 : F)⁻¹ • ·) hsum
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at this
    exact this
  have hsum_le : Module.finrank F (LinearMap.ker (Jmap x y - LinearMap.id)) +
      Module.finrank F (LinearMap.ker (Jmap x y + LinearMap.id)) ≤ 8 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (Jmap x y - LinearMap.id)) (LinearMap.ker (Jmap x y + LinearMap.id))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    have h2' := Submodule.finrank_le (LinearMap.ker (Jmap x y - LinearMap.id) ⊔
      LinearMap.ker (Jmap x y + LinearMap.id))
    rw [finrank_zornOct] at h2'
    omega
  exact ⟨hd1_le, by omega, hsum_le⟩

/-! ### Part 3: Counting Norm-1 Elements `|{x : ZornOct F | N(x) = 1}| = q^3 (q^4 - 1)` -/

theorem card_norm_eq_one [Fintype F] :
    cardSet {x : ZornOct F | x.norm = 1} =
      (Fintype.card F) ^ 3 * ((Fintype.card F) ^ 4 - 1) := by
  classical
  rw [cardSet_eq_card_filter]
  -- Biject ZornOct F with (Fin 4 → F) × (Fin 4 → F) so that norm(u, v) = ∑ i, u i * v i
  let e : ZornOct F ≃ (Fin 4 → F) × (Fin 4 → F) :=
    { toFun := fun x => (![x.a, x.u0, x.u1, x.u2], ![x.b, -x.v0, -x.v1, -x.v2])
      invFun := fun p => ⟨p.1 0, p.2 0, p.1 1, p.1 2, p.1 3, -p.2 1, -p.2 2, -p.2 3⟩
      left_inv := fun x => by cases x; simp
      right_inv := fun ⟨u, v⟩ => by
        ext i <;> fin_cases i <;> simp }
  have he_norm : ∀ x : ZornOct F, x.norm = ∑ i : Fin 4, (e x).1 i * (e x).2 i := by
    intro x; simp [e, norm, Fin.sum_univ_four]; ring
  have hcard_e : (Finset.univ.filter (fun x : ZornOct F => x.norm = 1)).card =
      (Finset.univ.filter (fun p : (Fin 4 → F) × (Fin 4 → F) =>
        ∑ i : Fin 4, p.1 i * p.2 i = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← he_norm x]; exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [he_norm, e.apply_symm_apply]; exact hp
  simp only [Set.mem_setOf_eq]
  rw [hcard_e, Finset.card_filter, Fintype.sum_prod_type]
  -- For u = 0, inner sum is 0; for u ≠ 0, inner sum is q^3
  have hinner : ∀ u : Fin 4 → F,
      (∑ v : Fin 4 → F, if (∑ i : Fin 4, u i * v i = 1) then (1 : ℕ) else 0) =
      if u = 0 then 0 else (Fintype.card F) ^ 3 := by
    intro u
    rw [← Finset.card_filter]
    by_cases hu : u = 0
    · subst hu
      rw [if_pos rfl]
      simp only [Pi.zero_apply]
      have hemp : Finset.univ.filter (fun v : Fin 4 → F => ∑ i : Fin 4, (0 : F) * v i = 1) = ∅ := by
        ext v; simp
      rw [hemp, Finset.card_empty]
    · rw [if_neg hu]
      have hex : ∃ i0 : Fin 4, u i0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      rcases hex with ⟨i0, hi0⟩
      -- Map v ↦ (fun j : {j : Fin 4 // j ≠ i0} => v j) is a bijection onto ({j // j ≠ i0} → F)
      let rest := {j : Fin 4 // j ≠ i0}
      let proj : (Fin 4 → F) → (rest → F) := fun v j => v j.1
      let lift : (rest → F) → (Fin 4 → F) := fun w i =>
        if h : i = i0 then (u i0)⁻¹ * (1 - ∑ j : rest, u j.1 * w j) else w ⟨i, h⟩
      have hcard_bij : (Finset.univ.filter (fun v : Fin 4 → F => ∑ i : Fin 4, u i * v i = 1)).card =
          (Finset.univ : Finset (rest → F)).card := by
        refine Finset.card_bij (fun v _ => proj v) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro v₁ hv₁ v₂ hv₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          ext i
          by_cases hi : i = i0
          · subst hi
            have hs1 : u i * v₁ i + ∑ j ∈ Finset.univ.erase i, u j * v₁ j = 1 := by
              rw [Finset.add_sum_erase Finset.univ (fun j => u j * v₁ j) (Finset.mem_univ i)]
              exact hv₁
            have hs2 : u i * v₂ i + ∑ j ∈ Finset.univ.erase i, u j * v₂ j = 1 := by
              rw [Finset.add_sum_erase Finset.univ (fun j => u j * v₂ j) (Finset.mem_univ i)]
              exact hv₂
            have hsame : ∑ j ∈ Finset.univ.erase i, u j * v₁ j =
                ∑ j ∈ Finset.univ.erase i, u j * v₂ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjne : j ≠ i := Finset.ne_of_mem_erase hj
              have := congrFun hEq ⟨j, hjne⟩
              dsimp only [proj] at this
              rw [this]
            rw [hsame] at hs1
            have hmul : u i * v₁ i = u i * v₂ i := add_right_cancel (hs1.trans hs2.symm)
            exact mul_left_cancel₀ hi0 hmul
          · exact congrFun hEq ⟨i, hi⟩
        · intro w _
          refine ⟨lift w, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have h0 : u i0 * lift w i0 = 1 - ∑ j : rest, u j.1 * w j := by
              simp only [lift, dite_true, ← mul_assoc, mul_inv_cancel₀ hi0, _root_.one_mul]
            have hrest : ∑ j ∈ Finset.univ.erase i0, u j * lift w j = ∑ j : rest, u j.1 * w j := by
              symm
              refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
              · intro j₁ _ j₂ _ h; exact Subtype.ext h
              · intro i hi
                exact ⟨⟨i, Finset.ne_of_mem_erase hi⟩, Finset.mem_univ _, rfl⟩
              · intro j _; simp [lift, j.2]
            rw [h0, hrest, sub_add_cancel]
          · ext ⟨j, hj⟩; simp [proj, lift, hj]
      rw [hcard_bij, Finset.card_univ, Fintype.card_fun]
      have hcard_rest : Fintype.card rest = 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard_rest]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun u : Fin 4 → F => u = 0)]
  have h0sum : ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → F => u = 0),
      (if u = 0 then 0 else (Fintype.card F) ^ 3) = 0 := by
    apply Finset.sum_eq_zero; intro u hu; rw [if_pos (Finset.mem_filter.mp hu).2]
  rw [h0sum, zero_add]
  have h1sum : ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → F => ¬ u = 0),
      (if u = 0 then 0 else (Fintype.card F) ^ 3) =
      (Finset.univ.filter (fun u : Fin 4 → F => ¬ u = 0)).card * (Fintype.card F) ^ 3 := by
    calc _ = ∑ _u ∈ Finset.univ.filter (fun u : Fin 4 → F => ¬ u = 0), (Fintype.card F) ^ 3 := by
            refine Finset.sum_congr rfl fun u hu => if_neg (Finset.mem_filter.mp hu).2
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [h1sum]
  have hcard_nz : (Finset.univ.filter (fun u : Fin 4 → F => ¬ u = 0)).card = (Fintype.card F) ^ 4 - 1 := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4 → F))) (p := fun u => u = 0)
    have h1 : (Finset.univ.filter (fun u : Fin 4 → F => u = 0)).card = 1 := by
      have : Finset.univ.filter (fun u : Fin 4 → F => u = 0) = {0} := by ext u; simp
      rw [this, Finset.card_singleton]
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcomp
    omega
  rw [hcard_nz, mul_comm]

end FieldOps

end ZornOct

/-! ### Part 4: The Paige Loops `PaigeExt F` (`M(q).2`) and `PaigeSimple F` (`M(q)`) -/

section PaigeLoops

variable (F : Type*) [Field F]

/-- Invertible elements of `ZornOct F`. -/
abbrev InvOct (F : Type*) [Field F] := {x : ZornOct F // x.norm ≠ 0}

instance : One (InvOct F) := ⟨⟨1, by rw [ZornOct.norm_one]; exact one_ne_zero⟩⟩

instance : Mul (InvOct F) :=
  ⟨fun x y => ⟨x.1 * y.1, by rw [ZornOct.norm_mul]; exact mul_ne_zero x.2 y.2⟩⟩

instance : Inv (InvOct F) :=
  ⟨fun x => ⟨(x.1.norm)⁻¹ • x.1.conj, by
    rw [ZornOct.norm_smul, ZornOct.norm_conj]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero x.2)) x.2⟩⟩

/-- Scaling equivalence on `InvOct F`: `x ~ y ↔ ∃ c : Fˣ, y = c • x`. -/
def paigeSetoid (F : Type*) [Field F] : Setoid (InvOct F) where
  r x y := ∃ c : Fˣ, y.1 = (c : F) • x.1
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := fun {x y} ⟨c, hc⟩ => ⟨c⁻¹, by rw [hc, smul_smul]; simp⟩
      trans := fun {x y z} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
        ⟨c₂ * c₁, by rw [hc₂, hc₁, smul_smul]; rfl⟩ }

/-- The full projective Paige loop `M(q).2` (all projective lines of invertible split octonions). -/
def PaigeExt (F : Type*) [Field F] : Type _ := Quotient (paigeSetoid F)

namespace PaigeExt

variable {F : Type*} [Field F]

def mk (x : InvOct F) : PaigeExt F := Quotient.mk (paigeSetoid F) x

theorem mk_surjective : Function.Surjective (mk (F := F)) := Quotient.exists_rep

theorem mk_eq_iff {x y : InvOct F} : mk x = mk y ↔ ∃ c : Fˣ, y.1 = (c : F) • x.1 :=
  Quotient.eq (r := paigeSetoid F)

instance : One (PaigeExt F) := ⟨mk 1⟩

instance : Mul (PaigeExt F) :=
  ⟨Quotient.lift₂ (fun x y => mk (x * y)) (fun x₁ y₁ x₂ y₂ ⟨c₁, h1⟩ ⟨c₂, h2⟩ =>
    Quotient.sound ⟨c₁ * c₂, by
      show x₂.1 * y₂.1 = ((c₁ * c₂ : Fˣ) : F) • (x₁.1 * y₁.1)
      rw [h1, h2, ZornOct.smul_mul, ZornOct.mul_smul, smul_smul]; rfl⟩)⟩

instance : Inv (PaigeExt F) :=
  ⟨Quotient.lift (fun x => mk x⁻¹) (fun x₁ x₂ ⟨c, hc⟩ =>
    Quotient.sound ⟨c⁻¹, by
      show (x₂.1.norm)⁻¹ • x₂.1.conj = ((c⁻¹ : Fˣ) : F) • ((x₁.1.norm)⁻¹ • x₁.1.conj)
      have hconj : x₂.1.conj = (c : F) • x₁.1.conj := by
        rw [hc]; ext <;> simp [ZornOct.conj]
      rw [hc, ZornOct.norm_smul, ← hc, hconj, smul_smul, smul_smul]
      congr 1
      have hc0 : (c : F) ≠ 0 := c.ne_zero
      rw [Units.val_inv_eq_inv_val]
      field_simp [hc0, x₁.2]⟩)⟩

@[simp] theorem mk_one : mk (1 : InvOct F) = 1 := rfl
@[simp] theorem mk_mul (x y : InvOct F) : mk (x * y) = mk x * mk y := rfl
@[simp] theorem mk_inv (x : InvOct F) : mk x⁻¹ = (mk x)⁻¹ := rfl

instance : MoufangLoop (PaigeExt F) where
  one_mul p := Quotient.inductionOn p fun x => by
    show mk (1 * x) = mk x; congr 1; apply Subtype.ext; exact ZornOct.one_mul x.1
  mul_one p := Quotient.inductionOn p fun x => by
    show mk (x * 1) = mk x; congr 1; apply Subtype.ext; exact ZornOct.mul_one x.1
  inv_mul_cancel_left p q := Quotient.inductionOn₂ p q fun x y => by
    show mk (x⁻¹ * (x * y)) = mk y
    congr 1; apply Subtype.ext
    show ((x.1.norm)⁻¹ • x.1.conj) * (x.1 * y.1) = y.1
    rw [ZornOct.smul_mul, ZornOct.conj_mul_cancel, smul_smul, inv_mul_cancel₀ x.2, one_smul]
  mul_inv_cancel_right p q := Quotient.inductionOn₂ p q fun x y => by
    show mk ((x * y) * y⁻¹) = mk x
    congr 1; apply Subtype.ext
    show (x.1 * y.1) * ((y.1.norm)⁻¹ • y.1.conj) = x.1
    rw [ZornOct.mul_smul, ZornOct.mul_conj_cancel, smul_smul, inv_mul_cancel₀ y.2, one_smul]
  moufang p q r := Quotient.inductionOn₃ p q r fun x y z => by
    show mk ((x * y) * (z * x)) = mk ((x * (y * z)) * x)
    congr 1; apply Subtype.ext; exact ZornOct.moufang x.1 y.1 z.1
  moufang_left p q r := Quotient.inductionOn₃ p q r fun x y z => by
    show mk (((x * y) * x) * z) = mk (x * (y * (x * z)))
    congr 1; apply Subtype.ext; exact ZornOct.moufang_left x.1 y.1 z.1

noncomputable instance [Fintype F] : Fintype (PaigeExt F) := by
  classical exact Quotient.fintype (paigeSetoid F)

/-- Projective association implies `(xy)z = λ (x(yz))` with `λ^2 = 1` (i.e. `λ = ±1`). -/
theorem assoc_iff_eigenvector (x y z : InvOct F) :
    Assoc (mk x) (mk y) (mk z) ↔
      z.1 ∈ LinearMap.ker (ZornOct.Jmap x.1 y.1 - LinearMap.id) ∨
      z.1 ∈ LinearMap.ker (ZornOct.Jmap x.1 y.1 + LinearMap.id) := by
  change mk ((x * y) * z) = mk (x * (y * z)) ↔ _
  rw [mk_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    change x.1 * (y.1 * z.1) = (c : F) • ((x.1 * y.1) * z.1) at hc
    have hnorm := congrArg ZornOct.norm hc
    rw [ZornOct.norm_smul] at hnorm
    have hne : ((x.1 * y.1) * z.1).norm ≠ 0 := ((x * y) * z).2
    have hsame : (x.1 * (y.1 * z.1)).norm = ((x.1 * y.1) * z.1).norm := by
      simp only [ZornOct.norm_mul]; ring
    rw [hsame] at hnorm
    have hc2 : (c : F) ^ 2 = 1 := by
      have : (1 : F) * ((x.1 * y.1) * z.1).norm = (c : F) ^ 2 * ((x.1 * y.1) * z.1).norm := by
        rw [_root_.one_mul]; exact hnorm
      exact (mul_right_cancel₀ hne this).symm
    have hpm : (c : F) = 1 ∨ (c : F) = -1 := sq_eq_one_iff.mp hc2
    have hJ : ZornOct.Jmap x.1 y.1 z.1 = (c : F) • z.1 := by
      have hxy : (x.1 * y.1).norm ≠ 0 := (x * y).2
      change ((x.1 * y.1).norm)⁻¹ • ((x.1 * y.1).conj * (x.1 * (y.1 * z.1))) = (c : F) • z.1
      rw [hc, ZornOct.mul_smul, ZornOct.conj_mul_cancel, smul_smul, smul_smul]
      congr 1; field_simp [hxy]
    rcases hpm with h1 | hm1
    · left
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hJ, h1, one_smul]
    · right
      simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, hJ, hm1, neg_smul, one_smul, neg_add_cancel]
  · intro h
    rcases h with h1 | hm1
    · simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h1
      refine ⟨1, ?_⟩
      change x.1 * (y.1 * z.1) = ((1 : Fˣ) : F) • ((x.1 * y.1) * z.1)
      have := congrArg ((x.1 * y.1) * ·) h1
      rw [ZornOct.mul_Jmap x.1 y.1 x.2 y.2] at this
      simpa using this
    · simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hm1
      have hJz : ZornOct.Jmap x.1 y.1 z.1 = -z.1 := eq_neg_of_add_eq_zero_left hm1
      refine ⟨-1, ?_⟩
      change x.1 * (y.1 * z.1) = ((-1 : Fˣ) : F) • ((x.1 * y.1) * z.1)
      have := congrArg ((x.1 * y.1) * ·) hJz
      rw [ZornOct.mul_Jmap x.1 y.1 x.2 y.2] at this
      have hneg : (x.1 * y.1) * (-z.1) = (-1 : F) • ((x.1 * y.1) * z.1) := by
        rw [← ZornOct.mul_smul]; congr 1; simp
      rw [hneg] at this
      exact this

end PaigeExt

/-- The simple Paige loop `M(q)`: projective lines in `PaigeExt F` admitting a norm-1 representative. -/
def PaigeSimple (F : Type*) [Field F] : Type _ :=
  {p : PaigeExt F // ∃ x : InvOct F, PaigeExt.mk x = p ∧ x.1.norm = 1}

namespace PaigeSimple

variable {F : Type*} [Field F]

def ofNormOne (x : ZornOct F) (hx : x.norm = 1) : PaigeSimple F :=
  ⟨PaigeExt.mk ⟨x, by rw [hx]; exact one_ne_zero⟩,
   ⟨⟨x, by rw [hx]; exact one_ne_zero⟩, rfl, hx⟩⟩

instance : One (PaigeSimple F) :=
  ⟨⟨1, ⟨1, rfl, ZornOct.norm_one⟩⟩⟩

instance : Mul (PaigeSimple F) :=
  ⟨fun p q => ⟨p.1 * q.1, by
    rcases p.2 with ⟨x, hx, hxn⟩
    rcases q.2 with ⟨y, hy, hyn⟩
    refine ⟨x * y, by rw [PaigeExt.mk_mul, hx, hy], ?_⟩
    show (x.1 * y.1).norm = 1
    rw [ZornOct.norm_mul, hxn, hyn, _root_.mul_one]⟩⟩

instance : Inv (PaigeSimple F) :=
  ⟨fun p => ⟨p.1⁻¹, by
    rcases p.2 with ⟨x, hx, hxn⟩
    refine ⟨x⁻¹, by rw [PaigeExt.mk_inv, hx], ?_⟩
    show ((x.1.norm)⁻¹ • x.1.conj).norm = 1
    rw [ZornOct.norm_smul, ZornOct.norm_conj, hxn]; simp⟩⟩

instance : MoufangLoop (PaigeSimple F) where
  one_mul p := Subtype.ext (MoufangLoop.one_mul p.1)
  mul_one p := Subtype.ext (MoufangLoop.mul_one p.1)
  inv_mul_cancel_left p q := Subtype.ext (MoufangLoop.inv_mul_cancel_left p.1 q.1)
  mul_inv_cancel_right p q := Subtype.ext (MoufangLoop.mul_inv_cancel_right p.1 q.1)
  moufang p q r := Subtype.ext (MoufangLoop.moufang p.1 q.1 r.1)
  moufang_left p q r := Subtype.ext (MoufangLoop.moufang_left p.1 q.1 r.1)

noncomputable instance [Fintype F] : Fintype (PaigeSimple F) := by
  classical exact Subtype.fintype _

/-- Exact order formula for `PaigeSimple F` (`M(q)`):
`2 * |M(q)| = q^3 (q^4 - 1)` for odd `q`, and `|M(q)| = q^3 (q^4 - 1)` for even `q`. -/
theorem card_paigeSimple_odd [Fintype F] (h2 : (2 : F) ≠ 0) :
    2 * Fintype.card (PaigeSimple F) = (Fintype.card F) ^ 3 * ((Fintype.card F) ^ 4 - 1) := by
  classical
  set S1 := Finset.univ.filter (fun x : ZornOct F => x.norm = 1)
  have hS1 : S1.card = (Fintype.card F) ^ 3 * ((Fintype.card F) ^ 4 - 1) := by
    simpa [S1, cardSet_eq_card_filter] using ZornOct.card_norm_eq_one (F := F)
  have hfib : ∀ p : PaigeSimple F,
      (S1.filter (fun x => ∃ hx : x.norm = 1, ofNormOne x hx = p)).card = 2 := by
    intro p
    rcases p.2 with ⟨x0, hx0_mk, hx0_n⟩
    have hset : S1.filter (fun x => ∃ hx : x.norm = 1, ofNormOne x hx = p) = {x0.1, -x0.1} := by
      ext y
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hyn, _, hEq⟩
        have hmk : PaigeExt.mk ⟨y, by rw [hyn]; exact one_ne_zero⟩ = PaigeExt.mk x0 :=
          (congrArg Subtype.val hEq).trans hx0_mk.symm
        rcases PaigeExt.mk_eq_iff.mp hmk with ⟨c, hc⟩
        have hn := congrArg ZornOct.norm hc
        rw [ZornOct.norm_smul, hyn, hx0_n, _root_.mul_one] at hn
        rcases sq_eq_one_iff.mp hn.symm with h1 | hm1
        · left; rw [h1, one_smul] at hc; exact hc.symm
        · right; rw [hm1, neg_smul, one_smul] at hc
          have := congrArg Neg.neg hc; simpa using this.symm
      · rintro (rfl | rfl)
        · exact ⟨hx0_n, hx0_n, Subtype.ext hx0_mk⟩
        · have hneg_n : (-x0.1).norm = 1 := by
            have : (-x0.1) = (-1 : F) • x0.1 := by simp
            rw [this, ZornOct.norm_smul, hx0_n]; simp
          refine ⟨hneg_n, hneg_n, Subtype.ext ?_⟩
          rw [← hx0_mk]
          change PaigeExt.mk ⟨-x0.1, _⟩ = PaigeExt.mk x0
          rw [PaigeExt.mk_eq_iff]
          exact ⟨-1, by simp⟩
    have hne : x0.1 ≠ -x0.1 := by
      intro heq
      have h2x : (2 : F) • x0.1 = 0 := by
        have : x0.1 + x0.1 = 0 := by nth_rw 2 [heq]; exact add_neg_cancel _
        simpa [two_smul] using this
      have hx0 : x0.1 = 0 := by
        have := congrArg ((2 : F)⁻¹ • ·) h2x
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at this; exact this
      rw [hx0, ZornOct.norm_zero] at hx0_n
      exact zero_ne_one hx0_n
    rw [hset, Finset.card_pair hne]
  have hsum : S1.card = ∑ p : PaigeSimple F,
      (S1.filter (fun x => ∃ hx : x.norm = 1, ofNormOne x hx = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hx
        have hxn : x.norm = 1 := (Finset.mem_filter.mp hx).2
        exact ⟨ofNormOne x hxn, hx, hxn, rfl⟩
      · rintro ⟨_, hx, _⟩; exact hx
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, rfl⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, hEq⟩
      exact hne hEq
  rw [hS1] at hsum
  simp_rw [hfib] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  linarith

theorem card_paigeSimple_even [Fintype F] (h2 : (2 : F) = 0) :
    Fintype.card (PaigeSimple F) = (Fintype.card F) ^ 3 * ((Fintype.card F) ^ 4 - 1) := by
  classical
  set S1 := Finset.univ.filter (fun x : ZornOct F => x.norm = 1)
  have hS1 : S1.card = (Fintype.card F) ^ 3 * ((Fintype.card F) ^ 4 - 1) := by
    simpa [S1, cardSet_eq_card_filter] using ZornOct.card_norm_eq_one (F := F)
  have hcard : Fintype.card (PaigeSimple F) = S1.card := by
    symm
    refine Finset.card_bij (fun x hx => ofNormOne x (Finset.mem_filter.mp hx).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : x₁.norm = 1 := (Finset.mem_filter.mp hx₁).2
      have h2' : x₂.norm = 1 := (Finset.mem_filter.mp hx₂).2
      have hmk := congrArg Subtype.val hEq
      rcases PaigeExt.mk_eq_iff.mp hmk with ⟨c, hc⟩
      have hn := congrArg ZornOct.norm hc
      rw [ZornOct.norm_smul, h1, h2', _root_.mul_one] at hn
      have hc1 : (c : F) = 1 := by
        have hsq : ((c : F) - 1) ^ 2 = 0 := by
          have : ((c : F) - 1) ^ 2 = (c : F) ^ 2 - (2 : F) * (c : F) + 1 := by ring
          rw [this, h2, MulZeroClass.zero_mul, sub_zero, hn.symm]
          have : (1 : F) + 1 = 2 := by ring
          rw [this, h2]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hc1, one_smul] at hc; exact hc.symm
    · intro p _
      rcases p.2 with ⟨x0, hx0_mk, hx0_n⟩
      refine ⟨x0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0_n⟩, Subtype.ext hx0_mk⟩
  rw [hcard, hS1]

theorem card_paigeSimple_le_ext [Fintype F] :
    Fintype.card (PaigeSimple F) ≤ Fintype.card (PaigeExt F) := by
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end PaigeSimple

/-! ### Part 5: Counting Projective Lines in a Subspace and the Strict Half-Size Bound -/

/-- The number of projective lines in `PaigeExt F` represented inside a `d`-dimensional subspace `W`
is at most `(q^d - 1) / (q - 1)` (written multiplicatively: `(q - 1) * count ≤ q^d - 1`). -/
theorem card_proj_subspace_le {F : Type*} [Field F] [Fintype F]
    (W : Submodule F (ZornOct F)) :
    (Fintype.card F - 1) *
      cardSet {p : PaigeExt F | ∃ x : InvOct F, PaigeExt.mk x = p ∧ x.1 ∈ W} ≤
      (Fintype.card F) ^ (Module.finrank F W) - 1 := by
  classical
  rw [cardSet_eq_card_filter]
  set P := Finset.univ.filter (fun p : PaigeExt F => p ∈ {p : PaigeExt F | ∃ x : InvOct F, PaigeExt.mk x = p ∧ x.1 ∈ W})
  set Wnz := (Finset.univ : Finset W).filter (fun w : W => w ≠ 0)
  have hcard_W : Fintype.card W = (Fintype.card F) ^ (Module.finrank F W) :=
    Module.card_eq_pow_finrank (K := F) (V := W)
  have hcard_W_pos : 1 ≤ (Fintype.card F) ^ (Module.finrank F W) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hcard_Wnz : Wnz.card = (Fintype.card F) ^ (Module.finrank F W) - 1 := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun w => w ≠ 0)
    have h0 : (Finset.univ.filter (fun w : W => ¬ w ≠ 0)).card = 1 := by
      have : Finset.univ.filter (fun w : W => ¬ w ≠ 0) = {0} := by ext w; simp
      rw [this, Finset.card_singleton]
    rw [h0, Finset.card_univ, hcard_W] at hcomp
    change Wnz.card + 1 = _ at hcomp
    omega
  have hchoose : ∀ p : P, ∃ x : InvOct F, PaigeExt.mk x = p.1 ∧ x.1 ∈ W := fun p =>
    (Finset.mem_filter.mp p.2).2
  let rep : P → InvOct F := fun p => Classical.choose (hchoose p)
  have hrep_mk : ∀ p : P, PaigeExt.mk (rep p) = p.1 := fun p => (Classical.choose_spec (hchoose p)).1
  have hrep_W : ∀ p : P, (rep p).1 ∈ W := fun p => (Classical.choose_spec (hchoose p)).2
  let f : P × Fˣ → W := fun ⟨p, c⟩ => ⟨(c : F) • (rep p).1, W.smul_mem (c : F) (hrep_W p)⟩
  have hf_mem : ∀ u : P × Fˣ, f u ∈ Wnz := by
    rintro ⟨p, c⟩
    simp only [Wnz, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have hval : (c : F) • (rep p).1 = 0 := congrArg Subtype.val h0
    have hnorm := congrArg ZornOct.norm hval
    rw [ZornOct.norm_smul, ZornOct.norm_zero] at hnorm
    exact mul_ne_zero (pow_ne_zero 2 c.ne_zero) (rep p).2 hnorm
  have hf_inj : Function.Injective f := by
    rintro ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ hEq
    have hval : (c₁ : F) • (rep p₁).1 = (c₂ : F) • (rep p₂).1 := congrArg Subtype.val hEq
    have hp : p₁ = p₂ := by
      apply Subtype.ext
      rw [← hrep_mk p₁, ← hrep_mk p₂, PaigeExt.mk_eq_iff]
      refine ⟨c₂⁻¹ * c₁, ?_⟩
      have := congrArg (((c₂⁻¹ : Fˣ) : F) • ·) hval
      rw [smul_smul, smul_smul, Units.inv_mul, one_smul] at this
      exact this.symm
    subst hp
    have hdiff : ((c₁ : F) - (c₂ : F)) • (rep p₁).1 = 0 := by rw [sub_smul, hval, sub_self]
    have hnorm := congrArg ZornOct.norm hdiff
    rw [ZornOct.norm_smul, ZornOct.norm_zero] at hnorm
    have hsub0 : (c₁ : F) - (c₂ : F) = 0 := by
      rcases mul_eq_zero.mp hnorm with hsq | hn
      · exact sq_eq_zero_iff.mp hsq
      · exact absurd hn (rep p₁).2
    exact Prod.ext rfl (Units.ext (sub_eq_zero.mp hsub0))
  have hle : Fintype.card (P × Fˣ) ≤ Wnz.card := by
    have := Finset.card_le_card (Finset.image_subset_iff.mpr (fun u _ => hf_mem u) :
      Finset.univ.image f ⊆ Wnz)
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ] at this
    exact this
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_units, hcard_Wnz, mul_comm] at hle
  exact hle

/-- Every finite field of characteristic 2 with fewer than 4 elements has cardinality 2. -/
private theorem card_eq_two_of_even_lt_four {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (hlt : Fintype.card F < 4) : Fintype.card F = 2 := by
  have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hne3 : Fintype.card F ≠ 3 := by
    intro h3
    have h3zero : (3 : F) = 0 := by
      have hlag : (Fintype.card F) • (1 : F) = 0 := card_nsmul_eq_zero
      rw [h3, nsmul_eq_mul, _root_.mul_one] at hlag
      exact_mod_cast hlag
    have h1zero : (1 : F) = 0 := by
      have : (3 : F) - (2 : F) = 1 := by norm_num
      rw [← this, h3zero, h2, sub_self]
    exact one_ne_zero h1zero
  omega

/-- Helper for `q = 2` (line 404): any `≤ 6`-dimensional subspace of `ZornOct F` (`|F| = 2`)
contains strictly fewer than `60` norm-1 vectors (at most `48`), via `paige_q2_zero_bound`. -/
private theorem card_norm_one_in_six_space_q2 {F : Type*} [Field F] [Fintype F]
    (hcard2 : Fintype.card F = 2)
    (W : Submodule F (ZornOct F)) [Fintype W] (hdim : Module.finrank F W ≤ 6) :
    2 * cardSet {w : W | w.1.norm = 1} < 120 := by
  classical
  rw [cardSet_eq_card_filter]
  let bW := Module.finBasis F W
  set d := Module.finrank F W
  have hd6 : d ≤ 6 := hdim
  obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
  have hdim_sum : Module.finrank F W + Module.finrank F W' = 8 := by
    rw [Submodule.finrank_add_eq_of_isCompl hcomp, ZornOct.finrank_zornOct]
  let bW' := Module.finBasis F W'
  -- Build `eF : ZMod 2 ≃+* F` directly from `Fintype.card F = 2`!
  have hF2 : ∀ a : F, a = 0 ∨ a = 1 := by
    intro a
    have hfin : ({0, 1} : Finset F) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le
      · intro u _; exact Finset.mem_univ u
      · rw [Finset.card_univ, Finset.card_pair zero_ne_one]; exact le_of_eq hcard2
    have ha : a ∈ ({0, 1} : Finset F) := hfin.symm ▸ Finset.mem_univ a
    simpa using ha
  have h11 : (1 : F) + 1 = 0 := by
    rcases hF2 (1 + 1) with h0 | h1
    · exact h0
    · exfalso; exact one_ne_zero (add_left_cancel (by simpa using h1 : (1 : F) + 1 = 1 + 0))
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  let toF : ZMod 2 → F := fun t => if t = 0 then 0 else 1
  let ofF : F → ZMod 2 := fun a => if a = 0 then 0 else 1
  let eF : ZMod 2 ≃+* F :=
    { toFun := toF
      invFun := ofF
      left_inv := fun t => by rcases hz2 t with rfl | rfl <;> simp [toF, ofF]
      right_inv := fun a => by rcases hF2 a with rfl | rfl <;> simp [toF, ofF]
      map_mul' := fun s t => by rcases hz2 s with rfl | rfl <;> rcases hz2 t with rfl | rfl <;> simp [toF]
      map_add' := fun s t => by
        rcases hz2 s with rfl | rfl <;> rcases hz2 t with rfl | rfl
        · simp [toF]
        · simp [toF]
        · simp [toF]
        · change toF ((1 : ZMod 2) + 1) = toF 1 + toF 1
          have h11z : (1 : ZMod 2) + 1 = 0 := rfl
          rw [h11z]; simp [toF, h11] }
  -- Basis vectors v_0, ..., v_5 in ZornOct F: first d are bW, next 6-d are from bW'
  let vec : Fin 6 → ZornOct F := fun i =>
    if h : i.val < d then (bW ⟨i.val, h⟩).1
    else (bW' ⟨i.val - d, by omega⟩).1
  let ψ : (Fin 6 → ZMod 2) → ZornOct F := fun t => ∑ i : Fin 6, (eF (t i)) • vec i
  have hψ_inj : Function.Injective ψ := by
    intro t₁ t₂ hEq
    have hdiff : ∑ i : Fin 6, (eF (t₁ i) - eF (t₂ i)) • vec i = 0 := by
      have : ψ t₁ - ψ t₂ = 0 := sub_eq_zero.mpr hEq
      simpa [ψ, Finset.sum_sub_distrib, sub_smul] using this
    let wPart : W := ∑ i : Fin d, (eF (t₁ ⟨i.1, by omega⟩) - eF (t₂ ⟨i.1, by omega⟩)) • bW i
    let w'Part : W' := ∑ j : Fin (6 - d),
      (eF (t₁ ⟨d + j.1, by omega⟩) - eF (t₂ ⟨d + j.1, by omega⟩)) • bW' ⟨j.1, by omega⟩
    have hsplit : (wPart : ZornOct F) + (w'Part : ZornOct F) = 0 := by
      rw [← hdiff]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin 6 => i.val < d)]
      congr 1
      · simp only [wPart, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i hi
          have hlt : i.1 < d := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩
        · intro i _; simp [vec, i.2]
      · simp only [w'Part, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        refine Finset.sum_bij (fun j _ => ⟨d + j.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
        · intro i hi
          have hge : ¬ i.1 < d := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.1 - d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro j _
          have hnot : ¬ (d + j.1 < d) := by omega
          simp [vec, hnot]
    have hw0 : wPart = 0 := by
      have hmem : (wPart : ZornOct F) ∈ W ⊓ W' := by
        refine ⟨wPart.2, ?_⟩
        have : (wPart : ZornOct F) = -(w'Part : ZornOct F) := eq_neg_of_add_eq_zero_left hsplit
        rw [this]; exact W'.neg_mem w'Part.2
      rw [hcomp.disjoint.eq_bot] at hmem
      exact Subtype.ext hmem
    have hw'0 : w'Part = 0 := by
      rw [hw0, Submodule.coe_zero, zero_add] at hsplit
      exact Subtype.ext hsplit
    have hcoeff1 : ∀ i : Fin d, t₁ ⟨i.1, by omega⟩ = t₂ ⟨i.1, by omega⟩ := by
      intro i
      have hli := Fintype.linearIndependent_iff.mp bW.linearIndependent
        (fun k => eF (t₁ ⟨k.1, by omega⟩) - eF (t₂ ⟨k.1, by omega⟩)) hw0 i
      exact eF.injective (sub_eq_zero.mp hli)
    have hcoeff2 : ∀ j : Fin (6 - d), t₁ ⟨d + j.1, by omega⟩ = t₂ ⟨d + j.1, by omega⟩ := by
      intro j
      have hli := Fintype.linearIndependent_iff.mp bW'.linearIndependent
        (fun k => if hk : k.1 < 6 - d then eF (t₁ ⟨d + k.1, by omega⟩) - eF (t₂ ⟨d + k.1, by omega⟩) else 0)
        (by
          rw [← hw'0]
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun k : Fin (Module.finrank F W') => k.1 < 6 - d)]
          have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank F W') => ¬ k.1 < 6 - d),
              (if hk : k.1 < 6 - d then (eF (t₁ ⟨d + k.1, by omega⟩) - eF (t₂ ⟨d + k.1, by omega⟩)) else 0) • bW' k = 0 := by
            apply Finset.sum_eq_zero; intro k hk; simp [(Finset.mem_filter.mp hk).2]
          rw [hz, add_zero]
          symm
          refine Finset.sum_bij (fun r _ => ⟨r.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
          · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro k hk
            exact ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩
          · intro r _; simp [r.2])
        ⟨j.1, by omega⟩
      simp only [j.2, dite_true] at hli
      exact eF.injective (sub_eq_zero.mp hli)
    ext i
    by_cases hi : i.1 < d
    · exact hcoeff1 ⟨i.1, hi⟩
    · have h := hcoeff2 ⟨i.1 - d, by omega⟩
      have heq : (⟨d + (i.1 - d), by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
      rwa [heq] at h
  have hW_sub_img : ∀ w : W, ∃ t : Fin 6 → ZMod 2, ψ t = w.1 := by
    intro w
    let t : Fin 6 → ZMod 2 := fun i =>
      if h : i.1 < d then eF.symm (bW.repr w ⟨i.1, h⟩) else 0
    refine ⟨t, ?_⟩
    have hsum : ψ t = ∑ i : Fin d, (bW.repr w i) • (bW i).1 := by
      simp only [ψ]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin 6 => i.1 < d)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => ¬ i.1 < d), eF (t i) • vec i = 0 := by
        apply Finset.sum_eq_zero; intro i hi; simp [t, (Finset.mem_filter.mp hi).2]
      rw [hz, add_zero]
      symm
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro i _; simp [t, vec, i.2]
    rw [hsum]
    have hrepr : ∑ i : Fin d, (bW.repr w i) • bW i = w := bW.sum_repr w
    have hval := congrArg (fun x : W => (x : ZornOct F)) hrepr
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
  have hle_cnt : (Finset.univ.filter (fun w : W => w ∈ {w : W | w.1.norm = 1})).card ≤
      (Finset.univ.filter (fun t : Fin 6 → ZMod 2 => (ψ t).norm = 1)).card := by
    refine Finset.card_le_card_of_injOn (fun w => Classical.choose (hW_sub_img w)) ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [Classical.choose_spec (hW_sub_img w)]; exact hw
    · intro w₁ _ w₂ _ hEq
      dsimp only at hEq
      have h1 := Classical.choose_spec (hW_sub_img w₁)
      have h2 := Classical.choose_spec (hW_sub_img w₂)
      rw [hEq] at h1
      exact Subtype.ext (h1.symm.trans h2)
  have hnorm_add : ∀ x y : ZornOct F, (x + y).norm = x.norm + y.norm + ZornOct.polar x y := by
    intro x y
    simp only [ZornOct.norm, ZornOct.polar, ZornOct.add_a, ZornOct.add_b, ZornOct.add_u0,
      ZornOct.add_u1, ZornOct.add_u2, ZornOct.add_v0, ZornOct.add_v1, ZornOct.add_v2]
    ring
  have hnorm_sum : ∀ (S : Finset (Fin 6)) (f : Fin 6 → ZornOct F),
      (∑ i ∈ S, f i).norm =
        (∑ i ∈ S, (f i).norm) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), ZornOct.polar (f i) (f j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro f; simp [ZornOct.norm_zero]
    | insert a s ha ih =>
      intro f
      rw [Finset.sum_insert ha, hnorm_add, ih, Finset.sum_insert ha, Finset.sum_insert ha]
      have hpol_sum : ∀ (T : Finset (Fin 6)),
          ZornOct.polar (f a) (∑ j ∈ T, f j) = ∑ j ∈ T, ZornOct.polar (f a) (f j) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [ZornOct.polar]
        | insert b t hb iht =>
          rw [Finset.sum_insert hb, ZornOct.polar_add_right, iht, Finset.sum_insert hb]
      rw [hpol_sum s]
      have hpart : ∑ j ∈ s, ZornOct.polar (f a) (f j) =
          (∑ j ∈ (insert a s).filter (fun j => a < j), ZornOct.polar (f a) (f j)) +
          ∑ j ∈ s.filter (fun j => j < a), ZornOct.polar (f j) (f a) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := fun j => a < j)]
        congr 1
        · congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hjs, hlt⟩; exact ⟨Or.inr hjs, hlt⟩
          · rintro ⟨rfl | hjs, hlt⟩
            · exact absurd hlt (lt_irrefl _)
            · exact ⟨hjs, hlt⟩
        · refine Finset.sum_bij (fun j _ => j) ?_ (fun _ _ _ _ h => h) ?_ (fun j _ => ZornOct.polar_symm _ _)
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjs, hna⟩
            have hne : j ≠ a := fun h => ha (h ▸ hjs)
            exact Finset.mem_filter.mpr ⟨hjs, lt_of_le_of_ne (not_lt.mp hna) hne⟩
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjs, hlt⟩
            exact ⟨j, Finset.mem_filter.mpr ⟨hjs, not_lt.mpr (le_of_lt hlt)⟩, rfl⟩
      have hinner : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (fun j => i < j), ZornOct.polar (f i) (f j) =
          (∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), ZornOct.polar (f i) (f j)) +
          ∑ i ∈ s.filter (fun i => i < a), ZornOct.polar (f i) (f a) := by
        have hterm : ∀ i ∈ s,
            ∑ j ∈ (insert a s).filter (fun j => i < j), ZornOct.polar (f i) (f j) =
            (∑ j ∈ s.filter (fun j => i < j), ZornOct.polar (f i) (f j)) +
            if i < a then ZornOct.polar (f i) (f a) else 0 := by
          intro i _
          by_cases hia : i < a
          · simp only [hia, ↓reduceIte]
            have hfilt : (insert a s).filter (fun j => i < j) = insert a (s.filter (fun j => i < j)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hjs, hij⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hjs, hij⟩
              · rintro (rfl | ⟨hjs, hij⟩)
                · exact ⟨Or.inl rfl, hia⟩
                · exact ⟨Or.inr hjs, hij⟩
            rw [hfilt, Finset.sum_insert (fun h => ha (Finset.mem_filter.mp h).1), add_comm]
          · simp only [hia, ↓reduceIte, add_zero]
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hjs, hij⟩
              · exact absurd hij hia
              · exact ⟨hjs, hij⟩
            · rintro ⟨hjs, hij⟩; exact ⟨Or.inr hjs, hij⟩
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
      rw [hpart, hinner]; ring
  have hnorm_quad : ∀ t : Fin 6 → ZMod 2,
      eF.symm (1 + (ψ t).norm) =
        1 + (∑ i : Fin 6, eF.symm ((vec i).norm) * t i) +
            (∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i < j),
              eF.symm (ZornOct.polar (vec i) (vec j)) * (t i * t j)) := by
    intro t
    have hψ_norm := hnorm_sum Finset.univ (fun i => eF (t i) • vec i)
    apply eF.injective
    rw [eF.apply_symm_apply]
    simp only [map_add, map_one, map_sum, map_mul, eF.apply_symm_apply]
    rw [hψ_norm]
    have h1 : ∀ i : Fin 6, (eF (t i) • vec i).norm = (vec i).norm * eF (t i) := by
      intro i
      rw [ZornOct.norm_smul, mul_comm]
      have hsq : (eF (t i)) ^ 2 = eF (t i) := by
        rw [← map_pow]; congr 1
        have : ∀ a : ZMod 2, a ^ 2 = a := by decide
        exact this (t i)
      rw [hsq]
    have h2 : ∀ i j : Fin 6,
        ZornOct.polar (eF (t i) • vec i) (eF (t j) • vec j) =
          ZornOct.polar (vec i) (vec j) * (eF (t i) * eF (t j)) := by
      intro i j
      rw [ZornOct.polar_smul_left, ZornOct.polar_smul_right]; ring
    simp_rw [h1, h2]
    ring
  -- Build the ANF support P : Finset (Finset (Fin 6))
  let P : Finset (Finset (Fin 6)) :=
    {∅} ∪
    (Finset.univ.filter (fun i : Fin 6 => eF.symm ((vec i).norm) = 1)).image (fun i => {i}) ∪
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ eF.symm (ZornOct.polar (vec p.1) (vec p.2)) = 1)).image
      (fun p => {p.1, p.2})
  have hP_ne : P.Nonempty := ⟨∅, by simp [P]⟩
  have hP_deg : ∀ S ∈ P, S.card ≤ 2 := by
    intro S hS
    simp only [P, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hS
    rcases hS with (rfl | ⟨i, _, rfl⟩) | ⟨p, _, rfl⟩
    · simp
    · simp
    · exact Finset.card_le_two
  have hP_eval : ∀ t : Fin 6 → ZMod 2, evalANF P t = eF.symm (1 + (ψ t).norm) := by
    intro t
    have hdisj1 : Disjoint ({∅} : Finset (Finset (Fin 6)))
        ((Finset.univ.filter (fun i : Fin 6 => eF.symm ((vec i).norm) = 1)).image (fun i => {i})) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rw [Finset.mem_singleton.mp h1] at h2
      rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
      exact (Finset.singleton_nonempty i).ne_empty hi
    have hdisj2 : Disjoint (({∅} : Finset (Finset (Fin 6))) ∪
        (Finset.univ.filter (fun i : Fin 6 => eF.symm ((vec i).norm) = 1)).image (fun i => {i}))
        (((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ eF.symm (ZornOct.polar (vec p.1) (vec p.2)) = 1)).image
          (fun p => {p.1, p.2})) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, rfl⟩
      have hlt : a < b := (Finset.mem_filter.mp hab).2.1
      have hcard2 : ({a, b} : Finset (Fin 6)).card = 2 := Finset.card_pair (ne_of_lt hlt)
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · rw [Finset.mem_singleton.mp h1a] at hcard2; simp at hcard2
      · rcases Finset.mem_image.mp h1b with ⟨i, _, hi⟩
        rw [← hi, Finset.card_singleton] at hcard2; omega
    unfold evalANF
    simp only [P]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, Finset.prod_empty]
    have hsum1 : ∑ S ∈ (Finset.univ.filter (fun i : Fin 6 => eF.symm ((vec i).norm) = 1)).image (fun i => {i}),
        ∏ i ∈ S, t i = ∑ i : Fin 6, eF.symm ((vec i).norm) * t i := by
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp only [Finset.prod_singleton]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (eF.symm ((vec i).norm)) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsum2 : ∑ S ∈ ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ eF.symm (ZornOct.polar (vec p.1) (vec p.2)) = 1)).image
          (fun p => {p.1, p.2}), ∏ i ∈ S, t i =
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i < j),
          eF.symm (ZornOct.polar (vec i) (vec j)) * (t i * t j) := by
      have hinj : Set.InjOn (fun p : Fin 6 × Fin 6 => ({p.1, p.2} : Finset (Fin 6)))
          (((Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ eF.symm (ZornOct.polar (vec p.1) (vec p.2)) = 1)) : Set _) := by
        rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
        dsimp only at hEq
        have hlt1 : a₁ < b₁ := (Finset.mem_filter.mp h₁).2.1
        have hlt2 : a₂ < b₂ := (Finset.mem_filter.mp h₂).2.1
        have ha1 : a₁ ∈ ({a₂, b₂} : Finset (Fin 6)) := hEq ▸ Finset.mem_insert_self a₁ {b₁}
        have hb1 : b₁ ∈ ({a₂, b₂} : Finset (Fin 6)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> first | rfl | omega
      rw [Finset.sum_image hinj]
      have hpair : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ eF.symm (ZornOct.polar (vec p.1) (vec p.2)) = 1),
          ∏ i ∈ ({p.1, p.2} : Finset (Fin 6)), t i = t p.1 * t p.2 := by
        intro p hp
        exact Finset.prod_pair (ne_of_lt (Finset.mem_filter.mp hp).2.1)
      rw [Finset.sum_congr rfl hpair, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hz2 (eF.symm (ZornOct.polar (vec i) (vec j))) with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp [hij]
    rw [hsum1, hsum2, hnorm_quad]
  have hzero_eq : (Finset.univ.filter (fun t : Fin 6 → ZMod 2 => (ψ t).norm = 1)).card =
      (Finset.univ.filter (fun t : Fin 6 → ZMod 2 => evalANF P t = 0)).card := by
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_eval]
    constructor
    · intro hn
      rw [hn]
      have h11' : (1 : F) + 1 = 0 := h11
      rw [h11', map_zero]
    · intro h0
      have h1 : 1 + (ψ t).norm = 0 := by
        have := congrArg eF h0; simpa using this
      have := congrArg (1 + ·) h1
      rw [← add_assoc, h11, zero_add, add_zero] at this
      exact this
  have hrm := paige_q2_zero_bound P hP_ne hP_deg
  omega

/-- **Unified Section 5.1 Bound**:
For any finite field `F` and invertible `x0, y0 : InvOct F` with `assocMap x0.1 y0.1 ≠ 0`,
the union `P1 ∪ P2` of projective lines in `ker(J - I)` and `ker(J + I)` satisfies
`2 * cardSet U < Fintype.card (PaigeSimple F)`. -/
private theorem paige_eigenspace_union_bound (F : Type*) [Field F] [Fintype F]
    (x0 y0 : InvOct F) (hD : ZornOct.assocMap x0.1 y0.1 ≠ 0) :
    2 * cardSet {p : PaigeExt F |
        ∃ z : InvOct F, PaigeExt.mk z = p ∧
          (z.1 ∈ LinearMap.ker (ZornOct.Jmap x0.1 y0.1 - LinearMap.id) ∨
           z.1 ∈ LinearMap.ker (ZornOct.Jmap x0.1 y0.1 + LinearMap.id))} <
      Fintype.card (PaigeSimple F) := by
  classical
  rw [cardSet_eq_card_filter]
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set W1 := LinearMap.ker (ZornOct.Jmap x0.1 y0.1 - LinearMap.id)
  set W2 := LinearMap.ker (ZornOct.Jmap x0.1 y0.1 + LinearMap.id)
  set P1 := Finset.univ.filter (fun p : PaigeExt F => ∃ z : InvOct F, PaigeExt.mk z = p ∧ z.1 ∈ W1)
  set P2 := Finset.univ.filter (fun p : PaigeExt F => ∃ z : InvOct F, PaigeExt.mk z = p ∧ z.1 ∈ W2)
  set U := Finset.univ.filter (fun p : PaigeExt F =>
    p ∈ {p : PaigeExt F | ∃ z : InvOct F, PaigeExt.mk z = p ∧ (z.1 ∈ W1 ∨ z.1 ∈ W2)})
  have hU_sub : U ⊆ P1 ∪ P2 := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨z, hz, h1 | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, h1⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, h2⟩⟩)
  have hF2_all : q = 2 → ∀ a : F, a = 0 ∨ a = 1 := by
    intro hq2' a
    have hfin : ({0, 1} : Finset F) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le
      · intro u _; exact Finset.mem_univ u
      · rw [Finset.card_univ, Finset.card_pair zero_ne_one]; exact le_of_eq hq2'
    have ha : a ∈ ({0, 1} : Finset F) := hfin.symm ▸ Finset.mem_univ a
    simpa using ha
  by_cases hchar2 : (2 : F) = 0
  · have hW_eq : W2 = W1 := by
      ext v
      simp only [W1, W2, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply]
      have hv : v + v = 0 := by
        have := congrArg (· • v) hchar2; simpa [two_smul] using this
      have hneg : -v = v := by
        have := congrArg (· + (-v)) hv; simpa [add_assoc] using this.symm
      rw [sub_eq_add_neg, hneg]
    have hP_eq : P2 = P1 := by simp only [P1, P2, hW_eq]
    rw [hP_eq, Finset.union_self] at hU_sub
    have hU_le : U.card ≤ P1.card := Finset.card_le_card hU_sub
    have hcard_simple := PaigeSimple.card_paigeSimple_even hchar2
    have hdim1 : Module.finrank F W1 ≤ 6 := by
      have hker := ZornOct.ker_Jmap_sub_id x0.1 y0.1 x0.2 y0.2
      rw [(LinearEquiv.ofEq W1 (LinearMap.ker (ZornOct.assocMap x0.1 y0.1)) hker).finrank_eq]
      exact ZornOct.finrank_ker_assocMap_le_six x0.1 y0.1 hD
    by_cases hq4 : 4 ≤ q
    · have hP1_le : (q - 1) * P1.card ≤ q ^ (Module.finrank F W1) - 1 := by
        have h := card_proj_subspace_le W1
        rw [cardSet_eq_card_filter] at h
        exact h
      have hpow : q ^ (Module.finrank F W1) ≤ q ^ 6 := Nat.pow_le_pow_right (by omega) hdim1
      have hbound := paige_even_bound q hq4
      have hmul_le : (q - 1) * (2 * U.card) ≤ 2 * (q ^ 6 - 1) := by
        calc (q - 1) * (2 * U.card)
            = 2 * ((q - 1) * U.card) := by ring
          _ ≤ 2 * ((q - 1) * P1.card) := by nlinarith
          _ ≤ 2 * (q ^ (Module.finrank F W1) - 1) := by omega
          _ ≤ 2 * (q ^ 6 - 1) := by omega
      have hstrict : (q - 1) * (2 * U.card) < (q - 1) * Fintype.card (PaigeSimple F) := by
        calc (q - 1) * (2 * U.card)
            ≤ 2 * (q ^ 6 - 1) := hmul_le
          _ < (q - 1) * (q ^ 3 * (q ^ 4 - 1)) := hbound
          _ = (q - 1) * Fintype.card (PaigeSimple F) := by rw [hcard_simple]
      exact Nat.lt_of_mul_lt_mul_left hstrict
    · have hq_eq2 : q = 2 := card_eq_two_of_even_lt_four hchar2 (by omega)
      have hnorm1 : ∀ z : InvOct F, z.1.norm = 1 := fun z =>
        (hF2_all hq_eq2 z.1.norm).resolve_left z.2
      have hP1_le_W1 : P1.card ≤ (Finset.univ.filter (fun w : W1 => w.1.norm = 1)).card := by
        have hrep : ∀ p ∈ P1, ∃ z : InvOct F, PaigeExt.mk z = p ∧ z.1 ∈ W1 :=
          fun p hp => (Finset.mem_filter.mp hp).2
        let g : PaigeExt F → W1 := fun p =>
          if hp : p ∈ P1 then ⟨(Classical.choose (hrep p hp)).1, (Classical.choose_spec (hrep p hp)).2⟩
          else 0
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro p hp
          have hp' : p ∈ P1 := hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, g, hp', dite_true]
          exact hnorm1 (Classical.choose (hrep p hp'))
        · intro p₁ hp₁ p₂ hp₂ hEq
          have h1' : p₁ ∈ P1 := hp₁
          have h2' : p₂ ∈ P1 := hp₂
          simp only [g, h1', h2', dite_true] at hEq
          have hval : (Classical.choose (hrep p₁ h1')).1 = (Classical.choose (hrep p₂ h2')).1 :=
            congrArg (fun w : W1 => w.1) hEq
          have hsub : Classical.choose (hrep p₁ h1') = Classical.choose (hrep p₂ h2') := Subtype.ext hval
          have hm1 := (Classical.choose_spec (hrep p₁ h1')).1
          have hm2 := (Classical.choose_spec (hrep p₂ h2')).1
          rw [← hm1, ← hm2, hsub]
      have hq2_bd : 2 * (Finset.univ.filter (fun w : W1 => w.1.norm = 1)).card < 120 := by
        have h := card_norm_one_in_six_space_q2 hq_eq2 W1 hdim1
        rw [cardSet_eq_card_filter] at h
        exact h
      have h120 : Fintype.card (PaigeSimple F) = 120 := by
        rw [hcard_simple]; change q ^ 3 * (q ^ 4 - 1) = 120; rw [hq_eq2]; norm_num
      omega
  · have hq3 : 3 ≤ q := by
      by_contra hlt
      have hq2' : q = 2 := by omega
      rcases hF2_all hq2' (2 : F) with h0 | h1
      · exact hchar2 h0
      · have h10 : (1 : F) = 0 := by
          have : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero]; exact h1
          exact add_left_cancel this
        exact one_ne_zero h10
    obtain ⟨hd1, hd2, hdsum⟩ := ZornOct.finrank_eigenspaces_odd x0.1 y0.1 x0.2 y0.2 hD hchar2
    set d1 := Module.finrank F W1
    set d2 := Module.finrank F W2
    have hpow_sum : q ^ d1 + q ^ d2 ≤ q ^ 6 + q ^ 2 := by
      have hpow_mono : ∀ m n : ℕ, m ≤ n → q ^ m ≤ q ^ n := fun m n h => Nat.pow_le_pow_right (by omega) h
      by_cases ha6 : d1 = 6
      · rw [ha6]; have : d2 ≤ 2 := by omega
        exact Nat.add_le_add_left (hpow_mono d2 2 this) (q ^ 6)
      · have ha5 : d1 ≤ 5 := by omega
        have hq5_pos : 1 ≤ q ^ 5 := Nat.one_le_pow 5 q (by omega)
        have h2q5 : 2 * q ^ 5 ≤ q ^ 6 := by
          calc 2 * q ^ 5 ≤ q * q ^ 5 := Nat.mul_le_mul_right _ (by omega)
            _ = q ^ 6 := by rw [← pow_succ']
        have ha_le : q ^ d1 ≤ q ^ 5 := hpow_mono d1 5 ha5
        have hb_le : q ^ d2 ≤ q ^ 5 := hpow_mono d2 5 hd2
        omega
    have hU_le : U.card ≤ P1.card + P2.card :=
      le_trans (Finset.card_le_card hU_sub) (Finset.card_union_le P1 P2)
    have hP1_le : (q - 1) * P1.card ≤ q ^ d1 - 1 := by
      have h := card_proj_subspace_le W1; rw [cardSet_eq_card_filter] at h; exact h
    have hP2_le : (q - 1) * P2.card ≤ q ^ d2 - 1 := by
      have h := card_proj_subspace_le W2; rw [cardSet_eq_card_filter] at h; exact h
    have h1_le_qd1 : 1 ≤ q ^ d1 := Nat.one_le_pow d1 q (by omega)
    have h1_le_qd2 : 1 ≤ q ^ d2 := Nat.one_le_pow d2 q (by omega)
    have hmul_le : (q - 1) * U.card ≤ q ^ 6 + q ^ 2 - 2 := by
      have h1 : (q - 1) * (P1.card + P2.card) ≤ (q ^ d1 - 1) + (q ^ d2 - 1) := by
        rw [mul_add]; exact Nat.add_le_add hP1_le hP2_le
      have h2 : (q - 1) * U.card ≤ (q - 1) * (P1.card + P2.card) :=
        Nat.mul_le_mul_left _ hU_le
      omega
    have hodd_bd := paige_odd_bound q hq3
    have hcard_simple := PaigeSimple.card_paigeSimple_odd hchar2
    have h4 : 2 * ((q - 1) * (2 * U.card)) < 2 * ((q - 1) * Fintype.card (PaigeSimple F)) := by
      calc 2 * ((q - 1) * (2 * U.card))
          = 4 * ((q - 1) * U.card) := by ring
        _ ≤ 4 * (q ^ 6 + q ^ 2 - 2) := Nat.mul_le_mul_left 4 hmul_le
        _ < (q - 1) * (q ^ 3 * (q ^ 4 - 1)) := hodd_bd
        _ = (q - 1) * (2 * Fintype.card (PaigeSimple F)) := by rw [← hcard_simple]
        _ = 2 * ((q - 1) * Fintype.card (PaigeSimple F)) := by ring
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h4)

/-- **Section 5.1 Main Theorem for `PaigeExt F` (`M(q).2`)**:
For any finite field `F` and any `x, y : PaigeExt F`, if `S_xy x y ≠ Set.univ`, then
`2 * cardSet (S_xy x y) < Fintype.card (PaigeExt F)`. -/
theorem paigeExt_strict_half_bound (F : Type*) [Field F] [Fintype F]
    (x y : PaigeExt F) (hproper : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) < Fintype.card (PaigeExt F) := by
  classical
  rcases PaigeExt.mk_surjective x with ⟨x0, rfl⟩
  rcases PaigeExt.mk_surjective y with ⟨y0, rfl⟩
  have hD : ZornOct.assocMap x0.1 y0.1 ≠ 0 := by
    intro h0
    apply hproper
    ext z
    simp only [Set.mem_univ, iff_true]
    rcases PaigeExt.mk_surjective z with ⟨z0, rfl⟩
    show Assoc (PaigeExt.mk x0) (PaigeExt.mk y0) (PaigeExt.mk z0)
    rw [PaigeExt.assoc_iff_eigenvector]
    left
    rw [ZornOct.ker_Jmap_sub_id x0.1 y0.1 x0.2 y0.2, h0]
    trivial
  have hS_le : cardSet (S_xy (PaigeExt.mk x0) (PaigeExt.mk y0)) ≤
      cardSet {p : PaigeExt F |
        ∃ z : InvOct F, PaigeExt.mk z = p ∧
          (z.1 ∈ LinearMap.ker (ZornOct.Jmap x0.1 y0.1 - LinearMap.id) ∨
           z.1 ∈ LinearMap.ker (ZornOct.Jmap x0.1 y0.1 + LinearMap.id))} := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    refine Finset.card_le_card (fun p hp => ?_)
    have hmem : Assoc (PaigeExt.mk x0) (PaigeExt.mk y0) p := (Finset.mem_filter.mp hp).2
    rcases PaigeExt.mk_surjective p with ⟨z0, rfl⟩
    rw [PaigeExt.assoc_iff_eigenvector] at hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z0, rfl, hmem⟩⟩
  have hbd := paige_eigenspace_union_bound F x0 y0 hD
  have hle_ext := PaigeSimple.card_paigeSimple_le_ext (F := F)
  omega

/-- **Section 5.1 Main Theorem for `PaigeSimple F` (`M(q)`)**:
For any finite field `F` and any `x, y : PaigeSimple F`, if `S_xy x y ≠ Set.univ`, then
`2 * cardSet (S_xy x y) < Fintype.card (PaigeSimple F)`. -/
theorem paigeSimple_strict_half_bound (F : Type*) [Field F] [Fintype F]
    (x y : PaigeSimple F) (hproper : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) < Fintype.card (PaigeSimple F) := by
  classical
  rcases x.2 with ⟨x0, hx0_mk, _⟩
  rcases y.2 with ⟨y0, hy0_mk, _⟩
  have hD : ZornOct.assocMap x0.1 y0.1 ≠ 0 := by
    intro h0
    apply hproper
    ext z
    simp only [Set.mem_univ, iff_true]
    rcases z.2 with ⟨z0, hz0_mk, _⟩
    show (x * y) * z = x * (y * z)
    apply Subtype.ext
    show (x.1 * y.1) * z.1 = x.1 * (y.1 * z.1)
    rw [← hx0_mk, ← hy0_mk, ← hz0_mk]
    change Assoc (PaigeExt.mk x0) (PaigeExt.mk y0) (PaigeExt.mk z0)
    rw [PaigeExt.assoc_iff_eigenvector]
    left
    rw [ZornOct.ker_Jmap_sub_id x0.1 y0.1 x0.2 y0.2, h0]
    trivial
  have hS_le : cardSet (S_xy x y) ≤
      cardSet {p : PaigeExt F |
        ∃ z : InvOct F, PaigeExt.mk z = p ∧
          (z.1 ∈ LinearMap.ker (ZornOct.Jmap x0.1 y0.1 - LinearMap.id) ∨
           z.1 ∈ LinearMap.ker (ZornOct.Jmap x0.1 y0.1 + LinearMap.id))} := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro z hz
    have hmem : Assoc x y z := (Finset.mem_filter.mp hz).2
    rcases z.2 with ⟨z0, hz0_mk, _⟩
    have hass : Assoc (PaigeExt.mk x0) (PaigeExt.mk y0) (PaigeExt.mk z0) := by
      rw [hx0_mk, hy0_mk, hz0_mk]
      exact congrArg Subtype.val hmem
    rw [PaigeExt.assoc_iff_eigenvector] at hass
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z0, hz0_mk, hass⟩⟩)
  have hbd := paige_eigenspace_union_bound F x0 y0 hD
  omega

end PaigeLoops

end MoufangAssoc
