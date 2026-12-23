import MoufangAssoc.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

open scoped commutatorElement

/-!
# Section 3 (Part 1): Split Loop, Lift Bound, Transport Lemma (Lemma 4), and Half-Coset Lemma (Lemma 5)

This module proves the structural machinery of Section 3 of `Moufang-Associativity.tex`
completely unconditionally:
- `AffineExtension Q G p V`: finite Moufang loop `Q` coordinatized as `G × V` with
  multiplication `(x, u)(y, v) = (xy, p_{x,y} u + q_{x,y} v + b_{x,y})`.
- `SplitLoop E`: discarding `b_{x,y}` yields a Moufang loop `E` (`instMoufangLoopSplit`).
- `eq:liftbound` (`assocProb_le_half_add_half_goodProb`) and the equality tightness criterion
  (`p = 2` and rank-1 linear defect on every non-good triple).
- Nuclearity criterion `mem_nucleus_one_iff`: `(1, w) ∈ N(Q) ↔ ∀ B ∈ D0, B(1, w) = (1, w)`.
- **Lemma 4 (`lem:transport`)**: `I_inv`, `I_comm_P`, `d_I_perm`, `d : G →* MulAut D0`, `mem_Jz_iff`,
  `Imem_mul_right`, `d_commutator`, `d_Imem_eq`.
- Word representation `eq:word`, kernel invariance `Jz_mul_commutator`, exceptional subgroup `EK`,
  index formula `eq:index` (`index_H_inter_EK`), and **Lemma 5 (`lem:halfcoset`)**.
-/

namespace MoufangAssoc

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

private theorem perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  Equiv.symm_apply_apply σ x

/-- Data of an affine extension `Q ≃ G × V` of a group `G` by a finite `𝔽_p`-vector space `V`
(Proposition 3 setup). -/
structure AffineExtension (Q G : Type*) (p : ℕ) (V : Type*)
    [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V] where
  e : Q ≃ G × V
  pL : G → G → (V ≃ₗ[ZMod p] V)
  qL : G → G → (V ≃ₗ[ZMod p] V)
  b : G → G → V
  e_one : e 1 = (1, 0)
  e_mul : ∀ x y : Q,
    e (x * y) = ((e x).1 * (e y).1,
      pL (e x).1 (e y).1 (e x).2 + qL (e x).1 (e y).1 (e y).2 + b (e x).1 (e y).1)

/-- The split loop `E` obtained by setting `b_{x,y} = 0`. -/
@[ext]
structure SplitLoop {Q G : Type*} {p : ℕ} {V : Type*}
    [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    (E : AffineExtension Q G p V) where
  g : G
  v : V

instance instFintypeSplitLoop {Q G : Type*} {p : ℕ} {V : Type*}
    [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    [Fintype G] [Fintype V] (E : AffineExtension Q G p V) : Fintype (SplitLoop E) :=
  Fintype.ofEquiv (G × V)
    { toFun := fun ⟨g, v⟩ => ⟨g, v⟩
      invFun := fun ⟨g, v⟩ => (g, v)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

namespace AffineExtension

variable {Q G : Type*} {p : ℕ} {V : Type*}
variable [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
variable (E : AffineExtension Q G p V)

theorem e_mul_symm (x y : G) (u v : V) :
    E.e (E.e.symm (x, u) * E.e.symm (y, v)) = (x * y, E.pL x y u + E.qL x y v + E.b x y) := by
  simpa using E.e_mul (E.e.symm (x, u)) (E.e.symm (y, v))

theorem e_symm_one : E.e.symm (1, 0) = 1 := by
  apply E.e.injective; rw [E.e.apply_symm_apply, E.e_one]

theorem b_one_left (y : G) : E.b 1 y = 0 := by
  have h := E.e_mul_symm 1 y 0 0
  rw [E.e_symm_one, MoufangLoop.one_mul, E.e.apply_symm_apply] at h
  have hv := congrArg Prod.snd h
  simpa using hv.symm

theorem qL_one_left (y : G) (v : V) : E.qL 1 y v = v := by
  have h := E.e_mul_symm 1 y 0 v
  rw [E.e_symm_one, MoufangLoop.one_mul, E.e.apply_symm_apply] at h
  have hv := congrArg Prod.snd h
  simpa [E.b_one_left] using hv.symm

theorem b_one_right (x : G) : E.b x 1 = 0 := by
  have h := E.e_mul_symm x 1 0 0
  rw [E.e_symm_one, MoufangLoop.mul_one, E.e.apply_symm_apply] at h
  have hv := congrArg Prod.snd h
  simpa using hv.symm

theorem pL_one_right (x : G) (u : V) : E.pL x 1 u = u := by
  have h := E.e_mul_symm x 1 u 0
  rw [E.e_symm_one, MoufangLoop.mul_one, E.e.apply_symm_apply] at h
  have hv := congrArg Prod.snd h
  simpa [E.b_one_right] using hv.symm

/-- Linear part of the inverse map on fiber `x`. -/
def invLin (x : G) : V ≃ₗ[ZMod p] V where
  toFun := fun u => -(E.qL x x⁻¹).symm (E.pL x x⁻¹ u)
  invFun := fun w => -(E.pL x x⁻¹).symm (E.qL x x⁻¹ w)
  map_add' := fun u1 u2 => by simp [add_comm]
  map_smul' := fun c u => by simp
  left_inv := fun u => by simp
  right_inv := fun w => by simp

/-- Constant part of the inverse map on fiber `x`. -/
def invConst (x : G) : V := -(E.qL x x⁻¹).symm (E.b x x⁻¹)

theorem e_inv_symm (x : G) (u : V) :
    E.e ((E.e.symm (x, u))⁻¹) = (x⁻¹, E.invLin x u + E.invConst x) := by
  set z := (E.e.symm (x, u))⁻¹
  have hmul := E.e_mul (E.e.symm (x, u)) z
  rw [mul_inv_self, E.e_one, E.e.apply_symm_apply] at hmul
  have hg : x * (E.e z).1 = 1 := (congrArg Prod.fst hmul).symm
  have hg' : (E.e z).1 = x⁻¹ := by
    apply _root_.mul_left_cancel (a := x); rw [hg, mul_inv_cancel]
  have hv : E.pL x x⁻¹ u + E.qL x x⁻¹ (E.e z).2 + E.b x x⁻¹ = 0 := by
    have := (congrArg Prod.snd hmul).symm
    simpa [hg'] using this
  have hq : E.qL x x⁻¹ (E.e z).2 = -(E.pL x x⁻¹ u + E.b x x⁻¹) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hv]; abel
  have hv' : (E.e z).2 = E.invLin x u + E.invConst x := by
    calc (E.e z).2 = (E.qL x x⁻¹).symm (E.qL x x⁻¹ (E.e z).2) := ((E.qL x x⁻¹).symm_apply_apply _).symm
      _ = (E.qL x x⁻¹).symm (-(E.pL x x⁻¹ u + E.b x x⁻¹)) := by rw [hq]
      _ = E.invLin x u + E.invConst x := by
          simp only [invLin, invConst, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            map_neg, map_add, neg_add]
  exact Prod.ext hg' hv'

/-! ### Split loop `SplitLoop E` -/

def splitMul (a b : SplitLoop E) : SplitLoop E :=
  ⟨a.g * b.g, E.pL a.g b.g a.v + E.qL a.g b.g b.v⟩

def splitOne : SplitLoop E := ⟨1, 0⟩

def splitInv (a : SplitLoop E) : SplitLoop E :=
  ⟨a.g⁻¹, E.invLin a.g a.v⟩

instance instMulSplit : Mul (SplitLoop E) := ⟨E.splitMul⟩
instance instOneSplit : One (SplitLoop E) := ⟨E.splitOne⟩
instance instInvSplit : Inv (SplitLoop E) := ⟨E.splitInv⟩

@[simp] theorem split_mul_def (x y : G) (u v : V) :
    (⟨x, u⟩ : SplitLoop E) * ⟨y, v⟩ = ⟨x * y, E.pL x y u + E.qL x y v⟩ := rfl
@[simp] theorem split_one_def : (1 : SplitLoop E) = ⟨1, 0⟩ := rfl
@[simp] theorem split_inv_def (x : G) (u : V) :
    (⟨x, u⟩ : SplitLoop E)⁻¹ = ⟨x⁻¹, E.invLin x u⟩ := rfl

private theorem eq_of_affine_eq {α : Type*} {L1 L2 : α → V} {c1 c2 : V}
    (z : α) (hL1 : L1 z = 0) (hL2 : L2 z = 0)
    (heq : ∀ t : α, L1 t + c1 = L2 t + c2) : ∀ t : α, L1 t = L2 t := by
  have hc : c1 = c2 := by
    have := heq z; rwa [hL1, hL2, zero_add, zero_add] at this
  intro t
  have := heq t
  rw [hc] at this
  exact add_right_cancel this

private theorem affine_mul {g1 g2 : G} {u1 c1 u2 c2 : V} {q1 q2 : Q}
    (h1 : E.e q1 = (g1, u1 + c1)) (h2 : E.e q2 = (g2, u2 + c2)) :
    E.e (q1 * q2) = (g1 * g2,
      (E.pL g1 g2 u1 + E.qL g1 g2 u2) + (E.pL g1 g2 c1 + E.qL g1 g2 c2 + E.b g1 g2)) := by
  rw [E.e_mul, h1, h2]
  ext
  · rfl
  · simp only [map_add]; abel

private theorem affine_inv {g1 : G} {u1 c1 : V} {q1 : Q}
    (h1 : E.e q1 = (g1, u1 + c1)) :
    E.e q1⁻¹ = (g1⁻¹, E.invLin g1 u1 + (E.invLin g1 c1 + E.invConst g1)) := by
  have hq : q1 = E.e.symm (g1, u1 + c1) := by rw [← h1, E.e.symm_apply_apply]
  rw [hq, E.e_inv_symm]
  ext
  · rfl
  · simp only [map_add, add_assoc]

/-- The split loop `SplitLoop E` is a Moufang loop! -/
instance instMoufangLoopSplit : MoufangLoop (SplitLoop E) where
  one_mul := by
    rintro ⟨y, v⟩; ext <;> simp [E.qL_one_left]
  mul_one := by
    rintro ⟨x, u⟩; ext <;> simp [E.pL_one_right]
  inv_mul_cancel_left := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have heq : ∀ t : V × V,
        (E.pL x⁻¹ (x * y) (E.invLin x t.1) + E.qL x⁻¹ (x * y) (E.pL x y t.1 + E.qL x y t.2)) +
          (E.pL x⁻¹ (x * y) (E.invConst x) + E.qL x⁻¹ (x * y) (E.b x y) + E.b x⁻¹ (x * y)) =
        t.2 + 0 := by
      intro ⟨u', v'⟩
      have h1 : E.e (E.e.symm (x, u')) = (x, u' + 0) := by simp
      have h2 : E.e (E.e.symm (y, v')) = (y, v' + 0) := by simp
      have hinv := E.affine_inv h1
      have hxy := E.affine_mul h1 h2
      have hprod := E.affine_mul hinv hxy
      rw [MoufangLoop.inv_mul_cancel_left, E.e.apply_symm_apply] at hprod
      have hsnd := (congrArg Prod.snd hprod).symm
      simpa [map_zero, zero_add, add_zero] using hsnd
    have hlin := eq_of_affine_eq (0, 0) (by simp) rfl heq (u, v)
    ext
    · simp
    · simpa using hlin
  mul_inv_cancel_right := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have heq : ∀ t : V × V,
        (E.pL (x * y) y⁻¹ (E.pL x y t.1 + E.qL x y t.2) + E.qL (x * y) y⁻¹ (E.invLin y t.2)) +
          (E.pL (x * y) y⁻¹ (E.b x y) + E.qL (x * y) y⁻¹ (E.invConst y) + E.b (x * y) y⁻¹) =
        t.1 + 0 := by
      intro ⟨u', v'⟩
      have h1 : E.e (E.e.symm (x, u')) = (x, u' + 0) := by simp
      have h2 : E.e (E.e.symm (y, v')) = (y, v' + 0) := by simp
      have hxy := E.affine_mul h1 h2
      have hinv := E.affine_inv h2
      have hprod := E.affine_mul hxy hinv
      rw [MoufangLoop.mul_inv_cancel_right, E.e.apply_symm_apply] at hprod
      have hsnd := (congrArg Prod.snd hprod).symm
      simpa [map_zero, zero_add, add_zero] using hsnd
    have hlin := eq_of_affine_eq (0, 0) (by simp) rfl heq (u, v)
    ext
    · simp
    · simpa using hlin
  moufang := by
    rintro ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩
    set cL := E.pL (x * y) (z * x) (E.b x y) + E.qL (x * y) (z * x) (E.b z x) + E.b (x * y) (z * x)
    set cR := E.pL (x * (y * z)) x (E.qL x (y * z) (E.b y z) + E.b x (y * z)) + E.b (x * (y * z)) x
    have heq : ∀ t : V × V × V,
        (((⟨x, t.1⟩ : SplitLoop E) * ⟨y, t.2.1⟩) * (⟨z, t.2.2⟩ * ⟨x, t.1⟩)).v + cL =
        (((⟨x, t.1⟩ : SplitLoop E) * (⟨y, t.2.1⟩ * ⟨z, t.2.2⟩)) * ⟨x, t.1⟩).v + cR := by
      intro ⟨u', v', w'⟩
      have hx : E.e (E.e.symm (x, u')) = (x, u' + 0) := by simp
      have hy : E.e (E.e.symm (y, v')) = (y, v' + 0) := by simp
      have hz : E.e (E.e.symm (z, w')) = (z, w' + 0) := by simp
      have hL := E.affine_mul (E.affine_mul hx hy) (E.affine_mul hz hx)
      have hR := E.affine_mul (E.affine_mul hx (E.affine_mul hy hz)) hx
      rw [MoufangLoop.moufang] at hL
      have hsnd := congrArg Prod.snd (hL.symm.trans hR)
      simpa [cL, cR, map_zero, zero_add, add_zero, split_mul_def] using hsnd
    have hlin := eq_of_affine_eq (0, 0, 0) (by simp [split_mul_def]) (by simp [split_mul_def]) heq (u, v, w)
    ext
    · simp [mul_assoc]
    · exact hlin
  moufang_left := by
    rintro ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩
    set cL := E.pL ((x * y) * x) z (E.pL (x * y) x (E.b x y) + E.b (x * y) x) + E.b ((x * y) * x) z
    set cR := E.qL x (y * (x * z)) (E.qL y (x * z) (E.b x z) + E.b y (x * z)) + E.b x (y * (x * z))
    have heq : ∀ t : V × V × V,
        ((((⟨x, t.1⟩ : SplitLoop E) * ⟨y, t.2.1⟩) * ⟨x, t.1⟩) * ⟨z, t.2.2⟩).v + cL =
        ((⟨x, t.1⟩ : SplitLoop E) * (⟨y, t.2.1⟩ * (⟨x, t.1⟩ * ⟨z, t.2.2⟩))).v + cR := by
      intro ⟨u', v', w'⟩
      have hx : E.e (E.e.symm (x, u')) = (x, u' + 0) := by simp
      have hy : E.e (E.e.symm (y, v')) = (y, v' + 0) := by simp
      have hz : E.e (E.e.symm (z, w')) = (z, w' + 0) := by simp
      have hL := E.affine_mul (E.affine_mul (E.affine_mul hx hy) hx) hz
      have hR := E.affine_mul hx (E.affine_mul hy (E.affine_mul hx hz))
      rw [MoufangLoop.moufang_left] at hL
      have hsnd := congrArg Prod.snd (hL.symm.trans hR)
      simpa [cL, cR, map_zero, zero_add, add_zero, split_mul_def] using hsnd
    have hlin := eq_of_affine_eq (0, 0, 0) (by simp [split_mul_def]) (by simp [split_mul_def]) heq (u, v, w)
    ext
    · simp [mul_assoc]
    · exact hlin

/-! ### Equation `eq:liftbound` and tightness -/

/-- Linear part of the associativity defect at `(x, y, z) ∈ G^3`. -/
def assocDefect (x y z : G) : (V × V × V) →ₗ[ZMod p] V where
  toFun := fun ⟨u, v, w⟩ =>
    (((⟨x, u⟩ : SplitLoop E) * ⟨y, v⟩) * ⟨z, w⟩).v -
    ((⟨x, u⟩ : SplitLoop E) * (⟨y, v⟩ * ⟨z, w⟩)).v
  map_add' := fun ⟨u1, v1, w1⟩ ⟨u2, v2, w2⟩ => by
    simp only [split_mul_def, map_add]; abel
  map_smul' := fun c ⟨u, v, w⟩ => by
    simp only [split_mul_def, Prod.smul_mk, map_add, map_smul, RingHom.id_apply, smul_add, smul_sub]

/-- Constant part of the associativity defect at `(x, y, z) ∈ G^3`. -/
def constDefect (x y z : G) : V :=
  (E.pL (x * y) z (E.b x y) + E.b (x * y) z) -
  (E.qL x (y * z) (E.b y z) + E.b x (y * z))

theorem assoc_Q_iff_defect (x y z : G) (u v w : V) :
    Assoc (E.e.symm (x, u)) (E.e.symm (y, v)) (E.e.symm (z, w)) ↔
      E.assocDefect x y z (u, v, w) + E.constDefect x y z = 0 := by
  have hx : E.e (E.e.symm (x, u)) = (x, u + 0) := by simp
  have hy : E.e (E.e.symm (y, v)) = (y, v + 0) := by simp
  have hz : E.e (E.e.symm (z, w)) = (z, w + 0) := by simp
  have hL := E.affine_mul (E.affine_mul hx hy) hz
  have hR := E.affine_mul hx (E.affine_mul hy hz)
  simp only [map_zero, zero_add, add_zero] at hL hR
  unfold Assoc
  rw [← E.e.injective.eq_iff, hL, hR, Prod.mk.injEq, mul_assoc]
  simp only [true_and, assocDefect, constDefect, LinearMap.coe_mk, AddHom.coe_mk, split_mul_def]
  constructor
  · intro h; have h0 := sub_eq_zero.mpr h; rw [← h0]; abel
  · intro h; apply sub_eq_zero.mp; rw [← h]; abel

/-- A triple `(x, y, z) ∈ G^3` is *good* if its linear associator defect vanishes. -/
def IsGood (x y z : G) : Prop := E.assocDefect x y z = 0

theorem isGood_iff_split_assoc (x y z : G) :
    E.IsGood x y z ↔ ∀ u v w : V, Assoc (⟨x, u⟩ : SplitLoop E) ⟨y, v⟩ ⟨z, w⟩ := by
  constructor
  · intro h u v w
    have h0 := LinearMap.congr_fun h (u, v, w)
    simp only [assocDefect, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
    ext
    · simp [mul_assoc]
    · exact sub_eq_zero.mp h0
  · intro h
    refine LinearMap.ext fun ⟨u, v, w⟩ => ?_
    simp only [assocDefect, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    exact sub_eq_zero.mpr (congrArg SplitLoop.v (h u v w))

/-- Probability that a random triple in `G^3` is good. -/
noncomputable def goodProb [Fintype G] : ℚ :=
  letI := Classical.decPred (fun t : G × G × G => E.IsGood t.1 t.2.1 t.2.2)
  ((Finset.univ.filter (fun t : G × G × G => E.IsGood t.1 t.2.1 t.2.2)).card : ℚ) /
    ((Fintype.card G : ℚ) ^ 3)

/-- Helper: for any nonzero `𝔽_p`-linear map `T : W →ₗ[ZMod p] V` and `c : V`,
`2 * |{w : T w + c = 0}| ≤ |W|`, and equality forces `p = 2` and `Nat.card (range T) = 2`. -/
theorem linear_fiber_bound {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Fintype W] [Fintype V]
    (T : W →ₗ[ZMod p] V) (hT : T ≠ 0) (c : V) :
    2 * cardSet {w : W | T w + c = 0} ≤ Fintype.card W ∧
    (2 * cardSet {w : W | T w + c = 0} = Fintype.card W →
      p = 2 ∧ Nat.card (LinearMap.range T) = 2) := by
  classical
  rw [cardSet_eq_card_filter]
  set S := Finset.univ.filter (fun w : W => T w + c = 0)
  set K := Finset.univ.filter (fun w : W => T w = 0)
  have hS_le_K : S.card ≤ K.card := by
    by_cases hSne : S.Nonempty
    · rcases hSne with ⟨w0, hw0⟩
      have hw0' : T w0 + c = 0 := (Finset.mem_filter.mp hw0).2
      have hbij : S = K.image (w0 + ·) := by
        ext w
        simp only [S, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hw
          refine ⟨w - w0, ?_, add_sub_cancel w0 w⟩
          rw [map_sub]
          have : T w = -c := eq_neg_of_add_eq_zero_left hw
          have : T w0 = -c := eq_neg_of_add_eq_zero_left hw0'
          rw [‹T w = -c›, ‹T w0 = -c›, sub_self]
        · rintro ⟨k, hk, rfl⟩
          rw [map_add, hk, add_zero]; exact hw0'
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  have hfib_T : ∀ y : LinearMap.range T, (Finset.univ.filter (fun w : W => T w = y.1)).card = K.card := by
    rintro ⟨y, w0, rfl⟩
    have hbij : Finset.univ.filter (fun w : W => T w = T w0) = K.image (w0 + ·) := by
      ext w
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw; exact ⟨w - w0, by rw [map_sub, hw, sub_self], add_sub_cancel w0 w⟩
      · rintro ⟨k, hk, rfl⟩; rw [map_add, hk, add_zero]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  have hcard_W : Fintype.card W = K.card * Fintype.card (LinearMap.range T) := by
    have h' : (∑ y : LinearMap.range T, (Finset.univ.filter (fun w : W => T w = y.1)).card) =
        Fintype.card W := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨⟨T w, w, rfl⟩, rfl⟩
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (Subtype.ext (h1.symm.trans h2))
    rw [← h']
    simp_rw [hfib_T, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hrange_ge_p : p ≤ Fintype.card (LinearMap.range T) := by
    have hex : ∃ w1 : W, T w1 ≠ 0 := by
      by_contra h; push Not at h; apply hT; ext w; exact h w
    rcases hex with ⟨w1, hw1⟩
    let line : ZMod p → LinearMap.range T := fun a => ⟨a • T w1, a • w1, map_smul T a w1⟩
    have hinj : Function.Injective line := by
      intro a b hab
      have hsub : (a - b) • T w1 = 0 := by
        rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val hab
      by_contra hne
      have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
      have := congrArg ((a - b)⁻¹ • ·) hsub
      simp only [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at this
      exact hw1 this
    have hle := Fintype.card_le_of_injective line hinj
    rwa [ZMod.card] at hle
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨0, by simp [K]⟩
  have h2S : 2 * S.card ≤ Fintype.card W := by
    calc 2 * S.card ≤ 2 * K.card := Nat.mul_le_mul_left 2 hS_le_K
      _ ≤ p * K.card := Nat.mul_le_mul_right K.card hp2
      _ ≤ Fintype.card (LinearMap.range T) * K.card := Nat.mul_le_mul_right K.card hrange_ge_p
      _ = Fintype.card W := by rw [hcard_W, mul_comm]
  refine ⟨h2S, ?_⟩
  intro heq
  simp only [Set.mem_setOf_eq] at heq
  change 2 * S.card = Fintype.card W at heq
  have hrange_le2 : Fintype.card (LinearMap.range T) ≤ 2 := by nlinarith
  rw [Nat.card_eq_fintype_card]
  exact ⟨by omega, by omega⟩

/-- **Equation `eq:liftbound`**:
`assocProb Q ≤ 1/2 + 1/2 * goodProb E`, and equality forces `p = 2` and `Nat.card (range (assocDefect x y z)) = 2`
for every non-good triple `(x, y, z)`. -/
theorem assocProb_le_half_add_half_goodProb [Fintype Q] [Fintype G] [Fintype V] :
    assocProb Q ≤ 1 / 2 + 1 / 2 * E.goodProb ∧
    (assocProb Q = 1 / 2 + 1 / 2 * E.goodProb →
      ∀ x y z : G, ¬ E.IsGood x y z →
        p = 2 ∧ Nat.card (LinearMap.range (E.assocDefect x y z)) = 2) := by
  classical
  set nG := Fintype.card G
  set nV := Fintype.card V
  have hnG : 0 < nG := Fintype.card_pos_iff.mpr ⟨1⟩
  have hnV : 0 < nV := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcardQ : Fintype.card Q = nG * nV := by
    rw [Fintype.card_congr E.e, Fintype.card_prod]
  let φ : Q × Q × Q ≃ (G × G × G) × (V × V × V) :=
    { toFun := fun ⟨a, b, c⟩ => (((E.e a).1, (E.e b).1, (E.e c).1), ((E.e a).2, (E.e b).2, (E.e c).2))
      invFun := fun ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ => (E.e.symm (x, u), E.e.symm (y, v), E.e.symm (z, w))
      left_inv := fun ⟨a, b, c⟩ => by simp
      right_inv := fun ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ => by simp }
  set goodQ := Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)
  set goodG := Finset.univ.filter (fun t : G × G × G => E.IsGood t.1 t.2.1 t.2.2)
  set badG := Finset.univ.filter (fun t : G × G × G => ¬ E.IsGood t.1 t.2.1 t.2.2)
  let cnt : G × G × G → ℕ := fun t =>
    (Finset.univ.filter (fun w : V × V × V =>
      E.assocDefect t.1 t.2.1 t.2.2 w + E.constDefect t.1 t.2.1 t.2.2 = 0)).card
  have hcardV3 : Fintype.card (V × V × V) = nV ^ 3 := by
    simp only [Fintype.card_prod, pow_three, nV]
  have hgoodQ_eq : goodQ.card = ∑ t : G × G × G, cnt t := by
    have hbij : goodQ.card =
        (Finset.univ.filter (fun p : (G × G × G) × (V × V × V) =>
          E.assocDefect p.1.1 p.1.2.1 p.1.2.2 p.2 + E.constDefect p.1.1 p.1.2.1 p.1.2.2 = 0)).card := by
      refine Finset.card_bij (fun t _ => φ t) ?_ ?_ ?_
      · intro ⟨a, b, c⟩ ht
        simp only [goodQ, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have h' := E.assoc_Q_iff_defect (E.e a).1 (E.e b).1 (E.e c).1 (E.e a).2 (E.e b).2 (E.e c).2
        simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h'
        exact h'.mp ht
      · intro t1 _ t2 _ h; exact φ.injective h
      · intro ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ hu
        refine ⟨φ.symm ((x, y, z), (u, v, w)), ?_, φ.apply_symm_apply _⟩
        simp only [goodQ, φ, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact (E.assoc_Q_iff_defect x y z u v w).mpr hu
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext t; exact (Finset.card_filter _ _).symm
  have hcnt_le_good : ∀ t ∈ goodG, 2 * cnt t ≤ 2 * nV ^ 3 := by
    intro t _
    have hle : cnt t ≤ Fintype.card (V × V × V) := Finset.card_le_univ _
    rw [hcardV3] at hle; omega
  have hcnt_le_bad : ∀ t ∈ badG, 2 * cnt t ≤ nV ^ 3 := by
    intro t ht
    have hbad : E.assocDefect t.1 t.2.1 t.2.2 ≠ 0 := (Finset.mem_filter.mp ht).2
    have hb := (linear_fiber_bound (E.assocDefect t.1 t.2.1 t.2.2) hbad
      (E.constDefect t.1 t.2.1 t.2.2)).1
    rw [cardSet_eq_card_filter, hcardV3] at hb
    exact hb
  have hsplit : 2 * goodQ.card =
      ∑ t ∈ goodG, 2 * cnt t + ∑ t ∈ badG, 2 * cnt t := by
    rw [hgoodQ_eq, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (G × G × G))) (p := fun t => E.IsGood t.1 t.2.1 t.2.2)]
  have hsumG : goodG.card + badG.card = nG ^ 3 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (G × G × G))) (p := fun t => E.IsGood t.1 t.2.1 t.2.2)
    simpa [goodG, badG, Fintype.card_prod, pow_three, nG] using this
  have hkey_alg : goodG.card * (2 * nV ^ 3) + badG.card * nV ^ 3 = (nG ^ 3 + goodG.card) * nV ^ 3 := by
    rw [← hsumG]; ring
  have h1 : ∑ t ∈ goodG, 2 * cnt t ≤ goodG.card * (2 * nV ^ 3) := by
    calc ∑ t ∈ goodG, 2 * cnt t ≤ ∑ _t ∈ goodG, (2 * nV ^ 3) := Finset.sum_le_sum hcnt_le_good
      _ = goodG.card * (2 * nV ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : ∑ t ∈ badG, 2 * cnt t ≤ badG.card * nV ^ 3 := by
    calc ∑ t ∈ badG, 2 * cnt t ≤ ∑ _t ∈ badG, nV ^ 3 := Finset.sum_le_sum hcnt_le_bad
      _ = badG.card * nV ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
  have h2good_le : 2 * goodQ.card ≤ (nG ^ 3 + goodG.card) * nV ^ 3 := by omega
  have hprobQ : assocProb Q = (goodQ.card : ℚ) / ((nG : ℚ) ^ 3 * (nV : ℚ) ^ 3) := by
    unfold assocProb
    rw [hcardQ]
    push_cast
    rw [mul_pow]
  have hprobG : E.goodProb = (goodG.card : ℚ) / (nG : ℚ) ^ 3 := by
    unfold goodProb; congr 2
  have hnG3 : (0 : ℚ) < (nG : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hnG) 3
  have hnV3 : (0 : ℚ) < (nV : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hnV) 3
  have hle_q : assocProb Q ≤ 1 / 2 + 1 / 2 * E.goodProb := by
    rw [hprobQ, hprobG]
    have hcast : (2 : ℚ) * (goodQ.card : ℚ) ≤ ((nG : ℚ) ^ 3 + (goodG.card : ℚ)) * (nV : ℚ) ^ 3 := by
      exact_mod_cast h2good_le
    rw [div_le_iff₀ (mul_pos hnG3 hnV3)]
    have : (1 / 2 + 1 / 2 * ((goodG.card : ℚ) / (nG : ℚ) ^ 3)) * ((nG : ℚ) ^ 3 * (nV : ℚ) ^ 3) =
        (((nG : ℚ) ^ 3 + (goodG.card : ℚ)) * (nV : ℚ) ^ 3) / 2 := by
      field_simp [ne_of_gt hnG3]
    rw [this]
    linarith
  refine ⟨hle_q, ?_⟩
  intro heq x y z hbad
  have heq_nat : 2 * goodQ.card = (nG ^ 3 + goodG.card) * nV ^ 3 := by
    rw [hprobQ, hprobG] at heq
    have hq : (2 : ℚ) * (goodQ.card : ℚ) = ((nG : ℚ) ^ 3 + (goodG.card : ℚ)) * (nV : ℚ) ^ 3 := by
      have hneG : (nG : ℚ) ^ 3 ≠ 0 := ne_of_gt hnG3
      have hneV : (nV : ℚ) ^ 3 ≠ 0 := ne_of_gt hnV3
      field_simp [hneG, hneV] at heq
      linarith
    exact_mod_cast hq
  have hbad_sum_eq : ∑ t ∈ badG, 2 * cnt t = ∑ _t ∈ badG, nV ^ 3 := by
    rw [Finset.sum_const, smul_eq_mul]; omega
  have ht_mem : (x, y, z) ∈ badG := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
  have hcnt_eq : 2 * cnt (x, y, z) = nV ^ 3 :=
    (Finset.sum_eq_sum_iff_of_le hcnt_le_bad).mp hbad_sum_eq (x, y, z) ht_mem
  have hbound := (linear_fiber_bound (E.assocDefect x y z) hbad (E.constDefect x y z)).2
  rw [cardSet_eq_card_filter, hcardV3] at hbound
  exact hbound hcnt_eq

/-! ### Section 3.2: Group `D0`, Kernels `Jz`, and Lemma 4 (`lem:transport`) -/

/-- Embedding of `G` into `SplitLoop E` as the zero section `g ↦ (g, 0)`. -/
def ιG (g : G) : SplitLoop E := ⟨g, 0⟩

@[simp] theorem ιG_mul (x y : G) : E.ιG (x * y) = E.ιG x * E.ιG y := by
  ext <;> simp [ιG]

@[simp] theorem ιG_one : E.ιG 1 = 1 := rfl

@[simp] theorem ιG_inv (x : G) : E.ιG x⁻¹ = (E.ιG x)⁻¹ := by
  ext <;> simp [ιG, invLin]

/-- Inner mapping `I(x, y) = L_{xy}⁻¹ L_x L_y` on `SplitLoop E`. -/
def I (x y : G) : Equiv.Perm (SplitLoop E) := Fmap (E.ιG x) (E.ιG y)

/-- The group `D0` generated by `{I(x, y) : x, y ∈ G}`. -/
def D0 : Subgroup (Equiv.Perm (SplitLoop E)) :=
  Subgroup.closure {σ | ∃ x y : G, σ = E.I x y}

/-- Element of `D0` corresponding to `I(x, y)`. -/
def Imem (x y : G) : E.D0 := ⟨E.I x y, Subgroup.subset_closure ⟨x, y, rfl⟩⟩

@[simp] theorem Imem_one_right (x : G) : E.Imem x 1 = 1 := by
  apply Subtype.ext
  change Fmap (E.ιG x) 1 = 1
  unfold Fmap
  rw [MoufangLoop.mul_one, L_one, mul_one, inv_mul_cancel]

theorem I_preserves_g (x y z : G) (v : V) : (E.I x y ⟨z, v⟩).g = z := by
  simp [I, Fmap, Equiv.Perm.mul_apply, ιG, mul_assoc]

theorem I_fixes_ιG (x y z : G) : E.I x y (E.ιG z) = E.ιG z := by
  ext <;> simp [I, Fmap, Equiv.Perm.mul_apply, ιG, invLin, mul_assoc]

theorem I_linear (x y z : G) :
    (∀ u v : V, (E.I x y ⟨z, u + v⟩).v = (E.I x y ⟨z, u⟩).v + (E.I x y ⟨z, v⟩).v) ∧
    (∀ (c : ZMod p) (u : V), (E.I x y ⟨z, c • u⟩).v = c • (E.I x y ⟨z, u⟩).v) := by
  constructor <;> intros <;>
    simp [I, Fmap, Equiv.Perm.mul_apply, ιG, invLin, map_add, map_smul]

theorem D0_preserves_g (B : E.D0) (z : G) (v : V) : (B.1 ⟨z, v⟩).g = z := by
  refine Subgroup.closure_induction (p := fun σ _ => ∀ z v, (σ ⟨z, v⟩).g = z) ?_ ?_ ?_ ?_ B.2 z v
  · rintro _ ⟨x, y, rfl⟩ z v; exact E.I_preserves_g x y z v
  · intro z v; rfl
  · intro σ τ _ _ ih1 ih2 z v
    change (σ (τ ⟨z, v⟩)).g = z
    have h2 : τ ⟨z, v⟩ = ⟨z, (τ ⟨z, v⟩).v⟩ := SplitLoop.ext (ih2 z v) rfl
    rw [h2]; exact ih1 z _
  · intro σ _ ih z v
    have h := ih (σ⁻¹ ⟨z, v⟩).g (σ⁻¹ ⟨z, v⟩).v
    change (σ (σ⁻¹ ⟨z, v⟩)).g = (σ⁻¹ ⟨z, v⟩).g at h
    rw [perm_apply_inv] at h
    exact h.symm

theorem D0_fixes_ιG (B : E.D0) (z : G) : B.1 (E.ιG z) = E.ιG z := by
  refine Subgroup.closure_induction (p := fun σ _ => ∀ z, σ (E.ιG z) = E.ιG z) ?_ ?_ ?_ ?_ B.2 z
  · rintro _ ⟨x, y, rfl⟩ z; exact E.I_fixes_ιG x y z
  · intro z; rfl
  · intro σ τ _ _ ih1 ih2 z; change σ (τ (E.ιG z)) = E.ιG z; rw [ih2, ih1]
  · intro σ _ ih z
    have := congrArg (σ⁻¹ ·) (ih z)
    simpa [perm_inv_apply] using this.symm

theorem D0_linear (B : E.D0) (z : G) :
    (∀ u v : V, (B.1 ⟨z, u + v⟩).v = (B.1 ⟨z, u⟩).v + (B.1 ⟨z, v⟩).v) ∧
    (∀ (c : ZMod p) (u : V), (B.1 ⟨z, c • u⟩).v = c • (B.1 ⟨z, u⟩).v) := by
  refine Subgroup.closure_induction
    (p := fun σ _ => (∀ z, (σ ⟨z, 0⟩).g = z) →
      (∀ z u v, (σ ⟨z, u + v⟩).v = (σ ⟨z, u⟩).v + (σ ⟨z, v⟩).v) ∧
      (∀ z (c : ZMod p) u, (σ ⟨z, c • u⟩).v = c • (σ ⟨z, u⟩).v))
    ?_ ?_ ?_ ?_ B.2 (fun z => E.D0_preserves_g B z 0) |> fun h => ⟨h.1 z, h.2 z⟩
  · rintro _ ⟨x, y, rfl⟩ _
    exact ⟨fun z => (E.I_linear x y z).1, fun z => (E.I_linear x y z).2⟩
  · intro _; exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro σ τ hσ hτ ih1 ih2 _
    have hgσ : ∀ z v, (σ ⟨z, v⟩).g = z := fun z v => E.D0_preserves_g ⟨σ, hσ⟩ z v
    have hgτ : ∀ z v, (τ ⟨z, v⟩).g = z := fun z v => E.D0_preserves_g ⟨τ, hτ⟩ z v
    have h1 := ih1 (fun z => hgσ z 0)
    have h2 := ih2 (fun z => hgτ z 0)
    refine ⟨fun z u v => ?_, fun z c u => ?_⟩
    · change (σ (τ ⟨z, u + v⟩)).v = (σ (τ ⟨z, u⟩)).v + (σ (τ ⟨z, v⟩)).v
      have ht : τ ⟨z, u + v⟩ = ⟨z, (τ ⟨z, u⟩).v + (τ ⟨z, v⟩).v⟩ :=
        SplitLoop.ext (hgτ z _) (h2.1 z u v)
      have hu : τ ⟨z, u⟩ = ⟨z, (τ ⟨z, u⟩).v⟩ := SplitLoop.ext (hgτ z u) rfl
      have hv : τ ⟨z, v⟩ = ⟨z, (τ ⟨z, v⟩).v⟩ := SplitLoop.ext (hgτ z v) rfl
      rw [ht, h1.1, ← hu, ← hv]
    · change (σ (τ ⟨z, c • u⟩)).v = c • (σ (τ ⟨z, u⟩)).v
      have ht : τ ⟨z, c • u⟩ = ⟨z, c • (τ ⟨z, u⟩).v⟩ := SplitLoop.ext (hgτ z _) (h2.2 z c u)
      have hu : τ ⟨z, u⟩ = ⟨z, (τ ⟨z, u⟩).v⟩ := SplitLoop.ext (hgτ z u) rfl
      rw [ht, h1.2, ← hu]
  · intro σ hσ ih _
    have hgσ : ∀ z v, (σ ⟨z, v⟩).g = z := fun z v => E.D0_preserves_g ⟨σ, hσ⟩ z v
    have hgi : ∀ z v, (σ⁻¹ ⟨z, v⟩).g = z := fun z v => E.D0_preserves_g ⟨σ⁻¹, E.D0.inv_mem hσ⟩ z v
    have h1 := ih (fun z => hgσ z 0)
    refine ⟨fun z u v => ?_, fun z c u => ?_⟩
    · have h : σ ⟨z, (σ⁻¹ ⟨z, u⟩).v + (σ⁻¹ ⟨z, v⟩).v⟩ = ⟨z, u + v⟩ := by
        ext
        · exact hgσ z _
        · rw [h1.1]
          have hu : ⟨z, (σ⁻¹ ⟨z, u⟩).v⟩ = σ⁻¹ ⟨z, u⟩ := SplitLoop.ext (hgi z u).symm rfl
          have hv : ⟨z, (σ⁻¹ ⟨z, v⟩).v⟩ = σ⁻¹ ⟨z, v⟩ := SplitLoop.ext (hgi z v).symm rfl
          rw [hu, hv, perm_apply_inv, perm_apply_inv]
      have h' := congrArg (fun a => (σ⁻¹ a).v) h
      simpa [perm_inv_apply] using h'.symm
    · have h : σ ⟨z, c • (σ⁻¹ ⟨z, u⟩).v⟩ = ⟨z, c • u⟩ := by
        ext
        · exact hgσ z _
        · rw [h1.2]
          have hu : ⟨z, (σ⁻¹ ⟨z, u⟩).v⟩ = σ⁻¹ ⟨z, u⟩ := SplitLoop.ext (hgi z u).symm rfl
          rw [hu, perm_apply_inv]
      have h' := congrArg (fun a => (σ⁻¹ a).v) h
      simpa [perm_inv_apply] using h'.symm

/-- Linear action of `B ∈ D0` on the fiber `V_z`. -/
def fiberAct (z : G) (B : E.D0) : V ≃ₗ[ZMod p] V where
  toFun := fun v => (B.1 ⟨z, v⟩).v
  invFun := fun v => (B⁻¹.1 ⟨z, v⟩).v
  map_add' := (E.D0_linear B z).1
  map_smul' := (E.D0_linear B z).2
  left_inv := fun v => by
    dsimp only
    have h : (⟨z, (B.1 ⟨z, v⟩).v⟩ : SplitLoop E) = B.1 ⟨z, v⟩ :=
      SplitLoop.ext (E.D0_preserves_g B z v).symm rfl
    rw [h]; exact congrArg SplitLoop.v (perm_inv_apply B.1 ⟨z, v⟩)
  right_inv := fun v => by
    dsimp only
    have h : (⟨z, (B⁻¹.1 ⟨z, v⟩).v⟩ : SplitLoop E) = B⁻¹.1 ⟨z, v⟩ :=
      SplitLoop.ext (E.D0_preserves_g B⁻¹ z v).symm rfl
    rw [h]; exact congrArg SplitLoop.v (perm_apply_inv B.1 ⟨z, v⟩)

/-- The pointwise stabilizer `Jz z` of fiber `V_z` in `D0`. -/
def Jz (z : G) : Subgroup E.D0 where
  carrier := {B | ∀ v : V, B.1 ⟨z, v⟩ = ⟨z, v⟩}
  one_mem' := fun _ => rfl
  mul_mem' := fun {A B} hA hB v => by
    change A.1 (B.1 ⟨z, v⟩) = ⟨z, v⟩; rw [hB v, hA v]
  inv_mem' := fun {A} hA v => by
    change A.1⁻¹ ⟨z, v⟩ = ⟨z, v⟩
    have := congrArg (A.1⁻¹ ·) (hA v)
    simpa [perm_inv_apply] using this.symm

instance Jz_normal (z : G) : (E.Jz z).Normal where
  conj_mem := fun B hB A v => by
    change A.1 (B.1 (A.1⁻¹ ⟨z, v⟩)) = ⟨z, v⟩
    have hg : A.1⁻¹ ⟨z, v⟩ = ⟨z, (A.1⁻¹ ⟨z, v⟩).v⟩ :=
      SplitLoop.ext (E.D0_preserves_g A⁻¹ z v) rfl
    rw [hg, hB _, ← hg, perm_apply_inv]

/-- Base kernel `J = J_1`. -/
abbrev J : Subgroup E.D0 := E.Jz 1

/-- Exact nuclearity criterion on the fiber `A = {1} × V`:
`e⁻¹(1, w) ∈ N(Q) ↔ ∀ B ∈ D0, B(1, w) = (1, w)`. -/
theorem mem_nucleus_one_iff (w : V) :
    E.e.symm (1, w) ∈ Nucleus Q ↔ ∀ B : E.D0, B.1 ⟨1, w⟩ = ⟨1, w⟩ := by
  have hstep : E.e.symm (1, w) ∈ Nucleus Q ↔ ∀ x y : G, E.I x y ⟨1, w⟩ = ⟨1, w⟩ := by
    rw [mem_nucleus_iff]
    constructor
    · intro hn x y
      have hass : Assoc (E.e.symm (x, 0)) (E.e.symm (y, 0)) (E.e.symm (1, w)) := (hn _ _).2.2
      rw [E.assoc_Q_iff_defect] at hass
      have hc : E.constDefect x y 1 = 0 := by
        simp [constDefect, E.pL_one_right, E.b_one_right]
      rw [hc, add_zero] at hass
      have hsp : Assoc (⟨x, 0⟩ : SplitLoop E) ⟨y, 0⟩ ⟨1, w⟩ := by
        ext
        · simp
        · exact sub_eq_zero.mp hass
      exact (assoc_iff_Fmap_fix (E.ιG x) (E.ιG y) ⟨1, w⟩).mp hsp
    · intro hI a b
      have hr : ∀ x' y' : Q, Assoc x' y' (E.e.symm (1, w)) := by
        intro x' y'
        set x := (E.e x').1; set u := (E.e x').2
        set y := (E.e y').1; set v := (E.e y').2
        have hx' : x' = E.e.symm (x, u) := by simp [x, u]
        have hy' : y' = E.e.symm (y, v) := by simp [y, v]
        rw [hx', hy', E.assoc_Q_iff_defect]
        have hc : E.constDefect x y 1 = 0 := by simp [constDefect, E.pL_one_right, E.b_one_right]
        rw [hc, add_zero]
        have hlin : E.assocDefect x y 1 (u, v, w) = E.assocDefect x y 1 (0, 0, w) := by
          simp only [assocDefect, LinearMap.coe_mk, AddHom.coe_mk, split_mul_def,
            E.pL_one_right, mul_one, map_add, map_zero, zero_add]
          abel
        rw [hlin]
        have hsp := (assoc_iff_Fmap_fix (E.ιG x) (E.ιG y) ⟨1, w⟩).mpr (hI x y)
        exact sub_eq_zero.mpr (congrArg SplitLoop.v hsp)
      exact ⟨assoc_cycle2 (hr a b), assoc_swap23 (hr a b), hr a b⟩
  rw [hstep]
  constructor
  · intro hI B
    refine Subgroup.closure_induction (p := fun σ _ => σ ⟨1, w⟩ = ⟨1, w⟩) ?_ rfl ?_ ?_ B.2
    · rintro _ ⟨x, y, rfl⟩; exact hI x y
    · intro σ τ _ _ ih1 ih2; change σ (τ ⟨1, w⟩) = ⟨1, w⟩; rw [ih2, ih1]
    · intro σ _ ih
      have := congrArg (σ⁻¹ ·) ih
      simpa [perm_inv_apply] using this.symm
  · intro hB x y; exact hB (E.Imem x y)

theorem J_ne_top_of_not_nuclear (hnotnuc : ¬ ∀ w : V, E.e.symm (1, w) ∈ Nucleus Q) :
    E.J ≠ ⊤ := by
  intro htop
  apply hnotnuc
  intro w
  rw [E.mem_nucleus_one_iff]
  intro B
  have hBJ : B ∈ E.J := by rw [htop]; trivial
  exact hBJ w

/-- Equation `eq:three`: goodness implies `I(x,y) ∈ J_z`, `I(x,z) ∈ J_y`, `I(y,z) ∈ J_x`. -/
theorem good_imp_three {x y z : G} (hg : E.IsGood x y z) :
    E.Imem x y ∈ E.Jz z ∧ E.Imem x z ∈ E.Jz y ∧ E.Imem y z ∈ E.Jz x := by
  rw [E.isGood_iff_split_assoc] at hg
  refine ⟨fun w => ?_, fun v => ?_, fun u => ?_⟩
  · exact (assoc_iff_Fmap_fix (E.ιG x) (E.ιG y) ⟨z, w⟩).mp (hg 0 0 w)
  · exact (assoc_iff_Fmap_fix (E.ιG x) (E.ιG z) ⟨y, v⟩).mp (assoc_swap23 (hg 0 v 0))
  · exact (assoc_iff_Fmap_fix (E.ιG y) (E.ιG z) ⟨x, u⟩).mp (assoc_cycle (hg u 0 0))

/-! ### Lemma 4 (`lem:transport`) -/

/-- `I(x, y)⁻¹ = I(y, x)`. -/
theorem I_inv (x y : G) : (E.I x y)⁻¹ = E.I y x := by
  have h1 : L (E.ιG y) * (L (E.ιG (y * x)))⁻¹ * L (E.ιG y) = L (E.ιG (y * x⁻¹)) := by
    rw [← L_inv, L_bol]
    congr 1; simp only [← E.ιG_inv, ← E.ιG_mul]; congr 1; group
  have h2 : L (E.ιG x) * L (E.ιG (y * x⁻¹)) * L (E.ιG x) = L (E.ιG (x * y)) := by
    rw [L_bol]; congr 1; simp only [← E.ιG_mul]; congr 1; group
  have h3 : L (E.ιG x) * L (E.ιG y) * (L (E.ιG (y * x)))⁻¹ * L (E.ιG y) * L (E.ιG x) =
      L (E.ιG (x * y)) := by
    calc L (E.ιG x) * L (E.ιG y) * (L (E.ιG (y * x)))⁻¹ * L (E.ιG y) * L (E.ιG x)
        = L (E.ιG x) * (L (E.ιG y) * (L (E.ιG (y * x)))⁻¹ * L (E.ιG y)) * L (E.ιG x) := by group
      _ = L (E.ιG x) * L (E.ιG (y * x⁻¹)) * L (E.ιG x) := by rw [h1]
      _ = L (E.ιG (x * y)) := h2
  have hprod : E.I x y * E.I y x = 1 := by
    unfold I Fmap
    rw [← E.ιG_mul, ← E.ιG_mul]
    calc (L (E.ιG (x * y)))⁻¹ * L (E.ιG x) * L (E.ιG y) *
            ((L (E.ιG (y * x)))⁻¹ * L (E.ιG y) * L (E.ιG x))
        = (L (E.ιG (x * y)))⁻¹ *
            (L (E.ιG x) * L (E.ιG y) * (L (E.ιG (y * x)))⁻¹ * L (E.ιG y) * L (E.ιG x)) := by group
      _ = (L (E.ιG (x * y)))⁻¹ * L (E.ιG (x * y)) := by rw [h3]
      _ = 1 := inv_mul_cancel _
  exact inv_eq_of_mul_eq_one_right hprod

/-- `I(x, y)` commutes with `P_s = L_s R_s`. -/
theorem I_comm_P (x y s : G) :
    E.I x y * (L (E.ιG s) * R (E.ιG s)) = (L (E.ιG s) * R (E.ιG s)) * E.I x y := by
  refine Equiv.ext fun t => ?_
  simp only [Equiv.Perm.mul_apply, L_apply, R_apply, I]
  have hsw := F_sandwich (E.ιG x) (E.ιG y) (E.ιG s) t
  have hfix : Fmap (E.ιG x) (E.ιG y) (E.ιG s) = E.ιG s := E.I_fixes_ιG x y s
  rw [hfix, flexible, flexible] at hsw
  exact hsw

private theorem L_conj_eq (s x : G) :
    L (E.ιG (s * x * s⁻¹)) =
      (L (E.ιG s) * R (E.ιG s) * R (E.ιG s)) * L (E.ιG x) *
      (L (E.ιG s) * R (E.ιG s) * R (E.ιG s))⁻¹ := by
  have h1 := L_mul_eq_P_L_Rinv (E.ιG s) (E.ιG (x * s⁻¹))
  have h2 := L_mul_eq_Rinv_L_P (E.ιG x) (E.ιG s⁻¹)
  rw [← E.ιG_mul, ← mul_assoc] at h1
  rw [← E.ιG_mul, E.ιG_inv, L_inv, R_inv, _root_.inv_inv] at h2
  rw [h1, h2]
  have hcomm : L (E.ιG s) * R (E.ιG s) = R (E.ιG s) * L (E.ιG s) := L_comm_R (E.ιG s)
  have hinv : (L (E.ιG s) * R (E.ιG s) * R (E.ιG s))⁻¹ =
      (L (E.ιG s))⁻¹ * (R (E.ιG s))⁻¹ * (R (E.ιG s))⁻¹ := by
    have hcomm' : (L (E.ιG s))⁻¹ * (R (E.ιG s))⁻¹ = (R (E.ιG s))⁻¹ * (L (E.ιG s))⁻¹ := by
      have := congrArg Inv.inv hcomm
      simpa [_root_.mul_inv_rev] using this.symm
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
    calc (R (E.ιG s))⁻¹ * ((R (E.ιG s))⁻¹ * (L (E.ιG s))⁻¹)
        = (R (E.ιG s))⁻¹ * ((L (E.ιG s))⁻¹ * (R (E.ιG s))⁻¹) := by rw [← hcomm']
      _ = ((R (E.ιG s))⁻¹ * (L (E.ιG s))⁻¹) * (R (E.ιG s))⁻¹ := by group
      _ = ((L (E.ιG s))⁻¹ * (R (E.ιG s))⁻¹) * (R (E.ιG s))⁻¹ := by rw [← hcomm']
  rw [hinv]
  group

/-- Action of `d_s(B) = L_s⁻¹ B L_s` on generators: `d_s(I(x,y)) = I(sxs⁻¹, sys⁻¹)`. -/
theorem d_I_perm (s x y : G) :
    (L (E.ιG s))⁻¹ * E.I x y * L (E.ιG s) = E.I (s * x * s⁻¹) (s * y * s⁻¹) := by
  set U := L (E.ιG s) * R (E.ιG s) * R (E.ιG s)
  set P := L (E.ιG s) * R (E.ιG s)
  have hU : U = (L (E.ιG s))⁻¹ * P * P := by
    simp only [U, P]
    have hcomm := L_comm_R (E.ιG s)
    calc L (E.ιG s) * R (E.ιG s) * R (E.ιG s)
        = (L (E.ιG s))⁻¹ * L (E.ιG s) * (L (E.ιG s) * R (E.ιG s)) * R (E.ιG s) := by group
      _ = (L (E.ιG s))⁻¹ * L (E.ιG s) * (R (E.ιG s) * L (E.ιG s)) * R (E.ιG s) := by rw [hcomm]
      _ = (L (E.ιG s))⁻¹ * (L (E.ιG s) * R (E.ιG s)) * (L (E.ιG s) * R (E.ιG s)) := by group
  have hI_conj : U * E.I x y * U⁻¹ = E.I (s * x * s⁻¹) (s * y * s⁻¹) := by
    have hxy : s * (x * y) * s⁻¹ = (s * x * s⁻¹) * (s * y * s⁻¹) := by group
    unfold I Fmap
    rw [← E.ιG_mul, ← E.ιG_mul, ← hxy]
    rw [E.L_conj_eq s (x * y), E.L_conj_eq s x, E.L_conj_eq s y]
    set W := L (E.ιG s) * R (E.ιG s) * R (E.ιG s)
    change W * ((L (E.ιG (x * y)))⁻¹ * L (E.ιG x) * L (E.ιG y)) * W⁻¹ =
      (W * L (E.ιG (x * y)) * W⁻¹)⁻¹ * (W * L (E.ιG x) * W⁻¹) * (W * L (E.ιG y) * W⁻¹)
    group
  have hcommP : E.I x y * P = P * E.I x y := E.I_comm_P x y s
  have hcommP2 : E.I x y * (P * P) = (P * P) * E.I x y := by
    calc E.I x y * (P * P) = (E.I x y * P) * P := by group
      _ = (P * E.I x y) * P := by rw [hcommP]
      _ = P * (E.I x y * P) := by group
      _ = P * (P * E.I x y) := by rw [hcommP]
      _ = (P * P) * E.I x y := by group
  rw [← hI_conj, hU]
  calc (L (E.ιG s))⁻¹ * E.I x y * L (E.ιG s)
      = (L (E.ιG s))⁻¹ * (E.I x y * (P * P)) * (P * P)⁻¹ * L (E.ιG s) := by group
    _ = (L (E.ιG s))⁻¹ * ((P * P) * E.I x y) * (P * P)⁻¹ * L (E.ιG s) := by rw [hcommP2]
    _ = (L (E.ιG s))⁻¹ * P * P * E.I x y * ((L (E.ιG s))⁻¹ * P * P)⁻¹ := by group

theorem d_mem_D0 (s : G) (B : E.D0) : (L (E.ιG s))⁻¹ * B.1 * L (E.ιG s) ∈ E.D0 := by
  refine Subgroup.closure_induction
    (p := fun σ _ => (L (E.ιG s))⁻¹ * σ * L (E.ιG s) ∈ E.D0) ?_ ?_ ?_ ?_ B.2
  · rintro _ ⟨x, y, rfl⟩
    rw [E.d_I_perm]
    exact Subgroup.subset_closure ⟨s * x * s⁻¹, s * y * s⁻¹, rfl⟩
  · simp [E.D0.one_mem]
  · intro σ τ _ _ ih1 ih2
    have : (L (E.ιG s))⁻¹ * (σ * τ) * L (E.ιG s) =
        ((L (E.ιG s))⁻¹ * σ * L (E.ιG s)) * ((L (E.ιG s))⁻¹ * τ * L (E.ιG s)) := by group
    rw [this]; exact E.D0.mul_mem ih1 ih2
  · intro σ _ ih
    have : (L (E.ιG s))⁻¹ * σ⁻¹ * L (E.ιG s) = ((L (E.ιG s))⁻¹ * σ * L (E.ιG s))⁻¹ := by group
    rw [this]; exact E.D0.inv_mem ih

/-- The transport automorphism `d_s(B) = L_s⁻¹ B L_s` of `D0`, as a homomorphism `G →* MulAut D0`. -/
def d : G →* MulAut E.D0 where
  toFun := fun s =>
    { toFun := fun B => ⟨(L (E.ιG s))⁻¹ * B.1 * L (E.ιG s), E.d_mem_D0 s B⟩
      invFun := fun B => ⟨(L (E.ιG s⁻¹))⁻¹ * B.1 * L (E.ιG s⁻¹), E.d_mem_D0 s⁻¹ B⟩
      map_mul' := fun A B => Subtype.ext (by
        change (L (E.ιG s))⁻¹ * (A.1 * B.1) * L (E.ιG s) =
          ((L (E.ιG s))⁻¹ * A.1 * L (E.ιG s)) * ((L (E.ιG s))⁻¹ * B.1 * L (E.ιG s))
        group)
      left_inv := fun B => Subtype.ext (by
        change (L (E.ιG s⁻¹))⁻¹ * ((L (E.ιG s))⁻¹ * B.1 * L (E.ιG s)) * L (E.ιG s⁻¹) = B.1
        rw [E.ιG_inv, L_inv]; group)
      right_inv := fun B => Subtype.ext (by
        change (L (E.ιG s))⁻¹ * ((L (E.ιG s⁻¹))⁻¹ * B.1 * L (E.ιG s⁻¹)) * L (E.ιG s) = B.1
        rw [E.ιG_inv, L_inv]; group) }
  map_one' := by
    refine MulEquiv.ext fun B => Subtype.ext (by
      change (L (E.ιG 1))⁻¹ * B.1 * L (E.ιG 1) = B.1
      rw [E.ιG_one, L_one]; group)
  map_mul' := fun s t => by
    ext B : 2
    refine Subgroup.closure_induction
      (p := fun σ _ =>
        (L (E.ιG (s * t)))⁻¹ * σ * L (E.ιG (s * t)) =
        (L (E.ιG s))⁻¹ * ((L (E.ιG t))⁻¹ * σ * L (E.ιG t)) * L (E.ιG s))
      ?_ ?_ ?_ ?_ B.2
    · rintro _ ⟨x, y, rfl⟩
      rw [E.d_I_perm (s * t), E.d_I_perm t, E.d_I_perm s]
      congr 1 <;> group
    · group
    · intro σ τ _ _ ih1 ih2
      calc (L (E.ιG (s * t)))⁻¹ * (σ * τ) * L (E.ιG (s * t))
          = ((L (E.ιG (s * t)))⁻¹ * σ * L (E.ιG (s * t))) *
            ((L (E.ιG (s * t)))⁻¹ * τ * L (E.ιG (s * t))) := by group
        _ = ((L (E.ιG s))⁻¹ * ((L (E.ιG t))⁻¹ * σ * L (E.ιG t)) * L (E.ιG s)) *
            ((L (E.ιG s))⁻¹ * ((L (E.ιG t))⁻¹ * τ * L (E.ιG t)) * L (E.ιG s)) := by rw [ih1, ih2]
        _ = (L (E.ιG s))⁻¹ * ((L (E.ιG t))⁻¹ * (σ * τ) * L (E.ιG t)) * L (E.ιG s) := by group
    · intro σ _ ih
      calc (L (E.ιG (s * t)))⁻¹ * σ⁻¹ * L (E.ιG (s * t))
          = ((L (E.ιG (s * t)))⁻¹ * σ * L (E.ιG (s * t)))⁻¹ := by group
        _ = ((L (E.ιG s))⁻¹ * ((L (E.ιG t))⁻¹ * σ * L (E.ιG t)) * L (E.ιG s))⁻¹ := by rw [ih]
        _ = (L (E.ιG s))⁻¹ * ((L (E.ιG t))⁻¹ * σ⁻¹ * L (E.ιG t)) * L (E.ιG s) := by group

theorem d_Imem (s x y : G) : E.d s (E.Imem x y) = E.Imem (s * x * s⁻¹) (s * y * s⁻¹) :=
  Subtype.ext (E.d_I_perm s x y)

theorem Imem_inv (x y : G) : (E.Imem x y)⁻¹ = E.Imem y x :=
  Subtype.ext (E.I_inv x y)

theorem mem_Jz_iff (s : G) (B : E.D0) : B ∈ E.Jz s ↔ E.d s B ∈ E.J := by
  constructor
  · intro hB v
    change (L (E.ιG s))⁻¹ (B.1 (L (E.ιG s) ⟨1, v⟩)) = ⟨1, v⟩
    have hL : L (E.ιG s) ⟨1, v⟩ = ⟨s, E.qL s 1 v⟩ := by
      ext <;> simp [ιG]
    rw [hL, hB _, ← hL, perm_inv_apply]
  · intro hB v
    have hL : ⟨s, v⟩ = L (E.ιG s) ⟨1, (E.qL s 1).symm v⟩ := by
      ext <;> simp [ιG]
    rw [hL]
    have hv := hB ((E.qL s 1).symm v)
    change (L (E.ιG s))⁻¹ (B.1 (L (E.ιG s) ⟨1, (E.qL s 1).symm v⟩)) = ⟨1, (E.qL s 1).symm v⟩ at hv
    have := congrArg (L (E.ιG s) ·) hv
    simpa [perm_apply_inv] using this

/-- Equation `eq:cross` (second half): `I(x, yz) = I(x, y) * d_y(I(x, z))`. -/
theorem Imem_mul_right (x y z : G) : E.Imem x (y * z) = E.Imem x y * E.d y (E.Imem x z) := by
  apply Subtype.ext
  change E.I x (y * z) = E.I x y * ((L (E.ιG y))⁻¹ * E.I x z * L (E.ιG y))
  set Pz := L (E.ιG z) * R (E.ιG z)
  have h1 : L (E.ιG (x * (y * z))) = (R (E.ιG z))⁻¹ * L (E.ιG (x * y)) * Pz := by
    have := L_mul_eq_Rinv_L_P (E.ιG (x * y)) (E.ιG z)
    rw [← E.ιG_mul, mul_assoc] at this
    simpa [Pz, mul_assoc] using this
  have h2 : L (E.ιG (y * z)) = (R (E.ιG z))⁻¹ * L (E.ιG y) * Pz := by
    have := L_mul_eq_Rinv_L_P (E.ιG y) (E.ιG z)
    rw [← E.ιG_mul] at this
    simpa [Pz, mul_assoc] using this
  have h3 : R (E.ιG z) * L (E.ιG x) * (R (E.ιG z))⁻¹ = (L (E.ιG z))⁻¹ * L (E.ιG (z * x)) := by
    have := L_mul_eq_P_L_Rinv (E.ιG z) (E.ιG x)
    rw [← E.ιG_mul] at this
    rw [this]; group
  have hcommPz : E.I x (y * z) * Pz = Pz * E.I x (y * z) := E.I_comm_P x (y * z) z
  have hIx : E.I x (y * z) = (L (E.ιG (x * y)))⁻¹ * (L (E.ιG z))⁻¹ * L (E.ιG (z * x)) * L (E.ιG y) := by
    have hcalc : E.I x (y * z) = Pz⁻¹ * (L (E.ιG (x * y)))⁻¹ * (R (E.ιG z) * L (E.ιG x) * (R (E.ιG z))⁻¹) * L (E.ιG y) * Pz := by
      unfold I Fmap
      rw [← E.ιG_mul, h1, h2]
      group
    rw [h3] at hcalc
    calc E.I x (y * z) = Pz * E.I x (y * z) * Pz⁻¹ := by rw [← hcommPz]; group
      _ = (L (E.ιG (x * y)))⁻¹ * (L (E.ιG z))⁻¹ * L (E.ιG (z * x)) * L (E.ιG y) := by
          rw [hcalc]; group
  have hIzx : L (E.ιG x) * E.I x z = (L (E.ιG z))⁻¹ * L (E.ιG (z * x)) := by
    rw [← E.I_inv z x]
    unfold I Fmap
    rw [← E.ιG_mul]
    group
  rw [hIx]
  calc (L (E.ιG (x * y)))⁻¹ * (L (E.ιG z))⁻¹ * L (E.ιG (z * x)) * L (E.ιG y)
      = (L (E.ιG (x * y)))⁻¹ * ((L (E.ιG z))⁻¹ * L (E.ιG (z * x))) * L (E.ιG y) := by group
    _ = (L (E.ιG (x * y)))⁻¹ * (L (E.ιG x) * E.I x z) * L (E.ιG y) := by rw [← hIzx]
    _ = ((L (E.ιG (x * y)))⁻¹ * L (E.ιG x) * L (E.ιG y)) * ((L (E.ιG y))⁻¹ * E.I x z * L (E.ιG y)) := by
        group
    _ = E.I x y * ((L (E.ιG y))⁻¹ * E.I x z * L (E.ιG y)) := by
        unfold I Fmap; rw [E.ιG_mul]

/-- Equation `eq:inner` (first half): `d_{[x, y]} = conj (I(x, y))`. -/
theorem d_commutator (x y : G) : E.d ⁅x, y⁆ = MulAut.conj (E.Imem x y) := by
  have hconj : ∀ B : E.D0, E.d (y * x) B = (E.Imem x y)⁻¹ * E.d (x * y) B * E.Imem x y := by
    intro B
    apply Subtype.ext
    have hdxy : (L (E.ιG (x * y)))⁻¹ * B.1 * L (E.ιG (x * y)) =
        (L (E.ιG y) * L (E.ιG x))⁻¹ * B.1 * (L (E.ιG y) * L (E.ιG x)) := by
      have h := congrArg (fun f : MulAut E.D0 => (f B).1) (map_mul E.d x y)
      change (L (E.ιG (x * y)))⁻¹ * B.1 * L (E.ιG (x * y)) =
        (L (E.ιG x))⁻¹ * ((L (E.ιG y))⁻¹ * B.1 * L (E.ιG y)) * L (E.ιG x) at h
      rw [h]; group
    have hLyxI : L (E.ιG y) * L (E.ιG x) = L (E.ιG (y * x)) * E.I y x := by
      unfold I Fmap; rw [E.ιG_mul]; group
    change (L (E.ιG (y * x)))⁻¹ * B.1 * L (E.ιG (y * x)) =
      (E.I x y)⁻¹ * ((L (E.ιG (x * y)))⁻¹ * B.1 * L (E.ιG (x * y))) * E.I x y
    rw [hdxy, hLyxI, ← E.I_inv x y]
    group
  refine MulEquiv.ext fun B => ?_
  have hcomm : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by simp [commutatorElement_def, mul_assoc]
  rw [hcomm, map_mul, map_inv]
  change E.d (x * y) ((E.d (y * x))⁻¹ B) = E.Imem x y * B * (E.Imem x y)⁻¹
  have hb := hconj ((E.d (y * x))⁻¹ B)
  have hcan : E.d (y * x) ((E.d (y * x))⁻¹ B) = B := by
    change (E.d (y * x) * (E.d (y * x))⁻¹) B = B; rw [mul_inv_cancel]; rfl
  rw [hcan] at hb
  calc E.d (x * y) ((E.d (y * x))⁻¹ B)
      = E.Imem x y * ((E.Imem x y)⁻¹ * E.d (x * y) ((E.d (y * x))⁻¹ B) * E.Imem x y) *
        (E.Imem x y)⁻¹ := by group
    _ = E.Imem x y * B * (E.Imem x y)⁻¹ := by rw [← hb]

/-- Equation `eq:inner` (second half): `d_s(I(x, y)) = I(s, [x, y]) * I(x, y)`. -/
theorem d_Imem_eq (s x y : G) : E.d s (E.Imem x y) = E.Imem s ⁅x, y⁆ * E.Imem x y := by
  apply Subtype.ext
  change (L (E.ιG s))⁻¹ * E.I x y * L (E.ιG s) = E.I s ⁅x, y⁆ * E.I x y
  set B := E.I x y
  set c := ⁅x, y⁆⁻¹
  have hcinv : c⁻¹ = ⁅x, y⁆ := by simp [c]
  have hc : compC (E.ιG x) (E.ιG y) = E.ιG c := by
    simp only [compC, c, commutatorElement_def, ← E.ιG_inv, ← E.ιG_mul]
    congr 1; group
  have hBconj := B_conj_L (E.ιG x) (E.ιG y) (E.ιG s)
  rw [show Fmap (E.ιG x) (E.ιG y) (E.ιG s) = E.ιG s from E.I_fixes_ιG x y s] at hBconj
  have hcomm : R (E.ιG c) * B * L (E.ιG s) = L (E.ιG s) * (R (E.ιG c) * B) := by
    have hRB : Bmap (E.ιG x) (E.ιG y) = R (E.ιG c) * B := by rw [Bmap, hc]; rfl
    rw [hRB] at hBconj
    calc R (E.ιG c) * B * L (E.ιG s)
        = (R (E.ιG c) * B * L (E.ιG s) * (R (E.ιG c) * B)⁻¹) * (R (E.ιG c) * B) := by group
      _ = L (E.ιG s) * (R (E.ιG c) * B) := by rw [hBconj]
  have hLcs : (R (E.ιG c))⁻¹ * L (E.ιG s) * R (E.ιG c) = L (E.ιG c) * L (E.ιG (c⁻¹ * s)) := by
    have h' := L_mul_eq_P_L_Rinv (E.ιG c⁻¹) (E.ιG s)
    rw [← E.ιG_mul, E.ιG_inv, L_inv, R_inv, _root_.inv_inv] at h'
    rw [hcinv, h']
    group
  have hratio : (L (E.ιG s))⁻¹ * B * L (E.ιG s) * B⁻¹ = E.I s ⁅x, y⁆ := by
    calc (L (E.ιG s))⁻¹ * B * L (E.ιG s) * B⁻¹
        = (L (E.ιG s))⁻¹ * (R (E.ιG c))⁻¹ * (R (E.ιG c) * B * L (E.ιG s)) * B⁻¹ := by group
      _ = (L (E.ιG s))⁻¹ * (R (E.ιG c))⁻¹ * (L (E.ιG s) * (R (E.ιG c) * B)) * B⁻¹ := by
          rw [hcomm]
      _ = (L (E.ιG s))⁻¹ * ((R (E.ιG c))⁻¹ * L (E.ιG s) * R (E.ιG c)) := by group
      _ = (L (E.ιG s))⁻¹ * (L (E.ιG c) * L (E.ιG (c⁻¹ * s))) := by rw [hLcs]
      _ = (E.I c⁻¹ s)⁻¹ := by
          unfold I Fmap
          rw [← E.ιG_mul]
          have hLc : L (E.ιG c) = (L (E.ιG c⁻¹))⁻¹ := by rw [E.ιG_inv, L_inv, _root_.inv_inv]
          rw [hLc]
          group
      _ = E.I s c⁻¹ := E.I_inv c⁻¹ s
      _ = E.I s ⁅x, y⁆ := by rw [hcinv]
  calc (L (E.ιG s))⁻¹ * B * L (E.ιG s)
      = ((L (E.ιG s))⁻¹ * B * L (E.ιG s) * B⁻¹) * B := by group
    _ = E.I s ⁅x, y⁆ * B := by rw [hratio]

/-! ### Section 3.3: `eq:word`, `E_K`, `eq:index`, and Lemma 5 (`lem:halfcoset`) -/

/-- Equation `eq:word` (forward): every `h ∈ commutator G` has a word `B ∈ D0` with
`d h = conj B` and `∀ x, I(x, h) = d_x(B) * B⁻¹`. -/
theorem word_of_commutator {h : G} (hh : h ∈ commutator G) :
    ∃ B : E.D0, E.d h = MulAut.conj B ∧ ∀ x : G, E.Imem x h = E.d x B * B⁻¹ := by
  refine Subgroup.closure_induction
    (p := fun h _ => ∃ B : E.D0, E.d h = MulAut.conj B ∧ ∀ x : G, E.Imem x h = E.d x B * B⁻¹)
    ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨a, _, b, _, rfl⟩
    refine ⟨E.Imem a b, E.d_commutator a b, fun x => ?_⟩
    rw [E.d_Imem_eq x a b]; group
  · refine ⟨1, by simp, fun x => ?_⟩
    rw [E.Imem_one_right, map_one, _root_.inv_one, mul_one]
  · rintro h1 h2 _ _ ⟨B, hBd, hBI⟩ ⟨C, hCd, hCI⟩
    refine ⟨B * C, by rw [map_mul, hBd, hCd, map_mul], fun x => ?_⟩
    rw [E.Imem_mul_right, hBI x, hCI x, hBd, map_mul (E.d x)]
    simp only [MulAut.conj_apply]
    group
  · rintro g1 _ ⟨B, hBd, hBI⟩
    refine ⟨B⁻¹, by rw [map_inv, hBd, map_inv], fun x => ?_⟩
    have hm1 : E.Imem x (g1 * g1⁻¹) = E.Imem x g1 * E.d g1 (E.Imem x g1⁻¹) :=
      E.Imem_mul_right x g1 g1⁻¹
    rw [mul_inv_cancel, E.Imem_one_right, hBI x, hBd] at hm1
    simp only [MulAut.conj_apply] at hm1
    have h2 : E.d x B * E.Imem x g1⁻¹ * B⁻¹ = 1 := by
      calc E.d x B * E.Imem x g1⁻¹ * B⁻¹
          = E.d x B * B⁻¹ * (B * E.Imem x g1⁻¹ * B⁻¹) := by group
        _ = 1 := hm1.symm
    have h3 : E.Imem x g1⁻¹ = (E.d x B)⁻¹ * B := by
      calc E.Imem x g1⁻¹ = (E.d x B)⁻¹ * (E.d x B * E.Imem x g1⁻¹ * B⁻¹) * B := by group
        _ = (E.d x B)⁻¹ * B := by rw [h2]; group
    rw [h3, map_inv, _root_.inv_inv]

/-- Equation `eq:word` (converse): every `B ∈ D0` arises from some `h ∈ commutator G`. -/
theorem commutator_of_word (B : E.D0) :
    ∃ h ∈ commutator G, E.d h = MulAut.conj B ∧ ∀ x : G, E.Imem x h = E.d x B * B⁻¹ := by
  let S : Subgroup E.D0 :=
    { carrier := {A | ∃ h ∈ commutator G, E.d h = MulAut.conj A ∧ ∀ x : G, E.Imem x h = E.d x A * A⁻¹}
      one_mem' := ⟨1, (commutator G).one_mem, by simp, fun x => by
        rw [E.Imem_one_right, map_one, _root_.inv_one, mul_one]⟩
      mul_mem' := by
        rintro A C ⟨h1, hh1, h1d, h1I⟩ ⟨h2, hh2, h2d, h2I⟩
        refine ⟨h1 * h2, (commutator G).mul_mem hh1 hh2, by rw [map_mul, h1d, h2d, map_mul], fun x => ?_⟩
        rw [E.Imem_mul_right, h1I x, h2I x, h1d, map_mul (E.d x)]
        simp only [MulAut.conj_apply]; group
      inv_mem' := by
        rintro A ⟨h1, hh1, h1d, h1I⟩
        refine ⟨h1⁻¹, (commutator G).inv_mem hh1, by rw [map_inv, h1d, map_inv], fun x => ?_⟩
        have hm1 := E.Imem_mul_right x h1 h1⁻¹
        rw [mul_inv_cancel, E.Imem_one_right, h1I x, h1d] at hm1
        simp only [MulAut.conj_apply] at hm1
        have h2 : E.d x A * E.Imem x h1⁻¹ * A⁻¹ = 1 := by
          calc E.d x A * E.Imem x h1⁻¹ * A⁻¹
              = E.d x A * A⁻¹ * (A * E.Imem x h1⁻¹ * A⁻¹) := by group
            _ = 1 := hm1.symm
        have h3 : E.Imem x h1⁻¹ = (E.d x A)⁻¹ * A := by
          calc E.Imem x h1⁻¹ = (E.d x A)⁻¹ * (E.d x A * E.Imem x h1⁻¹ * A⁻¹) * A := by group
            _ = (E.d x A)⁻¹ * A := by rw [h2]; group
        rw [h3, map_inv, _root_.inv_inv] }
  have hgen : ∀ a b : G, E.Imem a b ∈ S := fun a b =>
    ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b),
      E.d_commutator a b, fun x => by rw [E.d_Imem_eq x a b]; group⟩
  have hmem : ∀ σ (hσ : σ ∈ E.D0), (⟨σ, hσ⟩ : E.D0) ∈ S := by
    intro σ hσ
    refine Subgroup.closure_induction (p := fun σ hσ => (⟨σ, hσ⟩ : E.D0) ∈ S) ?_ ?_ ?_ ?_ hσ
    · rintro _ ⟨a, b, rfl⟩; exact hgen a b
    · exact S.one_mem
    · intro σ τ hσ hτ ih1 ih2; exact S.mul_mem ih1 ih2
    · intro σ hσ ih; exact S.inv_mem ih
  exact hmem B.1 B.2

/-- `J_z` depends only on the coset `z * [G, G]`. -/
theorem Jz_mul_commutator (z : G) {h : G} (hh : h ∈ commutator G) : E.Jz (z * h) = E.Jz z := by
  rcases E.word_of_commutator hh with ⟨B, hBd, _⟩
  ext A
  rw [E.mem_Jz_iff (z * h) A, E.mem_Jz_iff z A, map_mul, hBd]
  change E.d z (B * A * B⁻¹) ∈ E.J ↔ E.d z A ∈ E.J
  rw [map_mul, map_mul, map_inv]
  exact ⟨fun hmem => by
    have := (E.Jz_normal 1).conj_mem _ hmem (E.d z B)⁻¹
    simpa [mul_assoc] using this,
    fun hmem => (E.Jz_normal 1).conj_mem _ hmem (E.d z B)⟩

theorem d_commutator_preserves_Jz (z : G) {h : G} (hh : h ∈ commutator G) (A : E.D0) :
    E.d h A ∈ E.Jz z ↔ A ∈ E.Jz z := by
  rcases E.word_of_commutator hh with ⟨B, hBd, _⟩
  rw [hBd]
  change B * A * B⁻¹ ∈ E.Jz z ↔ A ∈ E.Jz z
  exact ⟨fun hmem => by
    have := (E.Jz_normal z).conj_mem _ hmem B⁻¹
    simpa [mul_assoc] using this,
    fun hmem => (E.Jz_normal z).conj_mem _ hmem B⟩

theorem mem_EK_iff_act_trivial (z x : G) :
    (∀ h ∈ commutator G, E.Imem x h ∈ E.Jz z) ↔
    (∀ B : E.D0, E.d x B * B⁻¹ ∈ E.Jz z) := by
  constructor
  · intro hx B
    rcases E.commutator_of_word B with ⟨h, hh, _, hI⟩
    rw [← hI x]; exact hx h hh
  · intro hx h hh
    rcases E.word_of_commutator hh with ⟨B, _, hI⟩
    rw [hI x]; exact hx B

theorem d_preserves_Jz_of_mem_EK [Fintype G] [Fintype V] {z x : G}
    (hx : ∀ B : E.D0, E.d x B * B⁻¹ ∈ E.Jz z) (B : E.D0) :
    E.d x B ∈ E.Jz z ↔ B ∈ E.Jz z := by
  classical
  have hsub : (E.Jz z).map (E.d x).toMonoidHom ≤ E.Jz z := by
    rintro _ ⟨A, hA, rfl⟩
    have hmul := (E.Jz z).mul_mem (hx A) hA
    simpa [mul_assoc] using hmul
  have hcard_eq : Fintype.card ((E.Jz z).map (E.d x).toMonoidHom) = Fintype.card (E.Jz z) := by
    exact Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ => ⟨(E.d x)⁻¹ a, by rcases ha with ⟨b, hb, rfl⟩; simpa using hb⟩
        invFun := fun ⟨b, hb⟩ => ⟨E.d x b, ⟨b, hb, rfl⟩⟩
        left_inv := fun ⟨a, ha⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨b, hb⟩ => Subtype.ext (by simp) }
  have hEq : (E.Jz z).map (E.d x).toMonoidHom = E.Jz z :=
    Subgroup.eq_of_le_of_card_ge hsub (by simp only [Nat.card_eq_fintype_card, hcard_eq, le_refl])
  constructor
  · intro hdx
    have hmem : E.d x B ∈ (E.Jz z).map (E.d x).toMonoidHom := by rw [hEq]; exact hdx
    rcases hmem with ⟨A, hA, hAB⟩
    rwa [← (E.d x).injective hAB]
  · intro hB
    exact hsub ⟨B, hB, rfl⟩

/-- The exceptional subgroup `E_{J_z} = {x ∈ G : ∀ h ∈ [G, G], I(x, h) ∈ J_z}`. -/
def EK (z : G) : Subgroup G where
  carrier := {x | ∀ B : E.D0, E.d x B * B⁻¹ ∈ E.Jz z}
  one_mem' := fun B => by simp [(E.Jz z).one_mem]
  mul_mem' := fun {x y} hx hy B => by
    show E.d (x * y) B * B⁻¹ ∈ E.Jz z
    rw [map_mul]
    have h1 : E.d x (E.d y B) * (E.d y B)⁻¹ ∈ E.Jz z := hx (E.d y B)
    have h2 : E.d y B * B⁻¹ ∈ E.Jz z := hy B
    have hmul := (E.Jz z).mul_mem h1 h2
    simpa [mul_assoc] using hmul
  inv_mem' := fun {x} hx B => by
    show E.d x⁻¹ B * B⁻¹ ∈ E.Jz z
    have h1 := hx (E.d x⁻¹ B)
    have hdx : E.d x (E.d x⁻¹ B) = B := by
      change (E.d x * E.d x⁻¹) B = B; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hdx] at h1
    have hinv := (E.Jz z).inv_mem h1
    simpa [mul_assoc] using hinv

theorem mem_EK_iff (z x : G) :
    x ∈ E.EK z ↔ ∀ h ∈ commutator G, E.Imem x h ∈ E.Jz z :=
  (E.mem_EK_iff_act_trivial z x).symm

/-- Equation `eq:index` (second half): `E_{J_z} = z⁻¹ E_J z`. -/
theorem mem_EK_conj (z x : G) :
    x ∈ E.EK z ↔ z * x * z⁻¹ ∈ E.EK 1 := by
  change (∀ B : E.D0, E.d x B * B⁻¹ ∈ E.Jz z) ↔
    (∀ C : E.D0, E.d (z * x * z⁻¹) C * C⁻¹ ∈ E.J)
  constructor
  · intro hx C
    have h := hx ((E.d z)⁻¹ C)
    rw [E.mem_Jz_iff] at h
    have hcan : E.d z ((E.d z)⁻¹ C) = C := by
      change (E.d z * (E.d z)⁻¹) C = C; rw [mul_inv_cancel]; rfl
    have heq : E.d z (E.d x ((E.d z)⁻¹ C) * ((E.d z)⁻¹ C)⁻¹) = E.d (z * x * z⁻¹) C * C⁻¹ := by
      simp only [map_mul, map_inv, hcan]
      rfl
    rwa [← heq]
  · intro hz B
    rw [E.mem_Jz_iff]
    have h := hz (E.d z B)
    have hcan : (E.d z)⁻¹ (E.d z B) = B := by
      change ((E.d z)⁻¹ * E.d z) B = B; rw [inv_mul_cancel]; rfl
    have heq : E.d (z * x * z⁻¹) (E.d z B) * (E.d z B)⁻¹ = E.d z (E.d x B * B⁻¹) := by
      simp only [map_mul, map_inv]
      change E.d z (E.d x ((E.d z)⁻¹ (E.d z B))) * (E.d z B)⁻¹ = E.d z (E.d x B) * (E.d z B)⁻¹
      rw [hcan]
    rwa [← heq]

/-- **Equation `eq:index` (first half)**:
`[H : H ∩ E_{J_z}] = [D0 / J_z : Z(D0 / J_z)]`, where `H = [G, G]`. -/
theorem index_H_inter_EK [Fintype G] [Fintype V] (z : G) :
    Nat.card (commutator G) * Nat.card (Subgroup.center (E.D0 ⧸ E.Jz z)) =
    Nat.card {h : G // h ∈ commutator G ∧ h ∈ E.EK z} * Nat.card (E.D0 ⧸ E.Jz z) := by
  classical
  set Qbar := E.D0 ⧸ E.Jz z
  let mkQ : E.D0 →* Qbar := QuotientGroup.mk' (E.Jz z)
  set ZQ := Subgroup.center Qbar
  have hwell : ∀ (h : G) (B1 B2 : E.D0),
      E.d h = MulAut.conj B1 → E.d h = MulAut.conj B2 →
      mkQ (B1 * B2⁻¹) ∈ ZQ := by
    intro h B1 B2 h1 h2
    rw [Subgroup.mem_center_iff]
    intro q
    rcases QuotientGroup.mk'_surjective (E.Jz z) q with ⟨A, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    have hconj' : B1 * (B2⁻¹ * A * B2) * B1⁻¹ = A := by
      have h' := MulEquiv.congr_fun (h1.symm.trans h2) (B2⁻¹ * A * B2)
      change B1 * (B2⁻¹ * A * B2) * B1⁻¹ = B2 * (B2⁻¹ * A * B2) * B2⁻¹ at h'
      have hA' : B2 * (B2⁻¹ * A * B2) * B2⁻¹ = A := by group
      exact h'.trans hA'
    calc A * (B1 * B2⁻¹) = (B1 * (B2⁻¹ * A * B2) * B1⁻¹) * (B1 * B2⁻¹) := by
          conv_lhs => rw [← hconj']
      _ = B1 * B2⁻¹ * A := by group
  have hwell_l : ∀ (h : G) (B1 B2 : E.D0),
      E.d h = MulAut.conj B1 → E.d h = MulAut.conj B2 →
      mkQ (B1⁻¹ * B2) ∈ ZQ := by
    intro h B1 B2 h1 h2
    have hm := hwell h B2 B1 h2 h1
    -- mkQ(B2 * B1⁻¹) ∈ ZQ, and ZQ is normal so conjugating by mkQ B1⁻¹ gives mkQ(B1⁻¹ * B2) ∈ ZQ!
    have hconj := Subgroup.mem_center_iff.mp hm (mkQ B1⁻¹)
    have heq : mkQ B1⁻¹ * mkQ (B2 * B1⁻¹) * (mkQ B1⁻¹)⁻¹ = mkQ (B1⁻¹ * B2) := by
      simp only [map_mul, map_inv]; group
    rw [← heq, hconj]
    simpa [map_mul, map_inv] using hm
  let chooseB : commutator G → E.D0 := fun h => Classical.choose (E.word_of_commutator h.2)
  have hchooseB : ∀ h : commutator G, E.d h.1 = MulAut.conj (chooseB h) :=
    fun h => (Classical.choose_spec (E.word_of_commutator h.2)).1
  let qZ : Qbar →* Qbar ⧸ ZQ := QuotientGroup.mk' ZQ
  let Ψ : commutator G →* Qbar ⧸ ZQ :=
    { toFun := fun h => qZ (mkQ (chooseB h))
      map_one' := by
        have h1 := hwell 1 (chooseB 1) 1 (hchooseB 1) (by simp)
        rw [_root_.inv_one, mul_one] at h1
        exact (QuotientGroup.eq_one_iff _).mpr h1
      map_mul' := fun h1 h2 => by
        rw [← map_mul, ← map_mul]
        apply QuotientGroup.eq.mpr
        have h12 : E.d (h1.1 * h2.1) = MulAut.conj (chooseB h1 * chooseB h2) := by
          rw [map_mul, hchooseB h1, hchooseB h2, map_mul]
        have hmem := hwell_l (h1.1 * h2.1) (chooseB (h1 * h2)) (chooseB h1 * chooseB h2)
          (hchooseB (h1 * h2)) h12
        simpa [map_mul, map_inv] using hmem }
  have hsurj : Function.Surjective Ψ := by
    intro u
    rcases QuotientGroup.mk'_surjective ZQ u with ⟨q, rfl⟩
    rcases QuotientGroup.mk'_surjective (E.Jz z) q with ⟨B, rfl⟩
    rcases E.commutator_of_word B with ⟨h, hh, hBd, _⟩
    refine ⟨⟨h, hh⟩, ?_⟩
    show qZ (mkQ (chooseB ⟨h, hh⟩)) = qZ (mkQ B)
    apply QuotientGroup.eq.mpr
    have hmem := hwell_l h (chooseB ⟨h, hh⟩) B (hchooseB ⟨h, hh⟩) hBd
    simpa [map_mul, map_inv] using hmem
  have hker : ∀ h : commutator G, h ∈ Ψ.ker ↔ h.1 ∈ E.EK z := by
    intro h
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk' ZQ (mkQ (chooseB h)) = 1 ↔ ∀ A : E.D0, E.d h.1 A * A⁻¹ ∈ E.Jz z
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    constructor
    · intro hcent A
      have hcomm := hcent (mkQ A)
      rw [hchooseB h, MulAut.conj_apply]
      rw [← QuotientGroup.eq_one_iff]
      change mkQ (chooseB h * A * (chooseB h)⁻¹ * A⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [← hcomm]; group
    · intro hEK q
      rcases QuotientGroup.mk'_surjective (E.Jz z) q with ⟨A, rfl⟩
      have hA := hEK A
      rw [hchooseB h, MulAut.conj_apply, ← QuotientGroup.eq_one_iff] at hA
      change mkQ (chooseB h * A * (chooseB h)⁻¹ * A⁻¹) = 1 at hA
      simp only [map_mul, map_inv] at hA
      calc mkQ A * mkQ (chooseB h)
          = (mkQ (chooseB h) * mkQ A * (mkQ (chooseB h))⁻¹ * (mkQ A)⁻¹)⁻¹ *
              (mkQ (chooseB h) * mkQ A) := by group
        _ = mkQ (chooseB h) * mkQ A := by rw [hA, _root_.inv_one, one_mul]
  have hcard1 : Fintype.card (commutator G) = Fintype.card Ψ.ker * Fintype.card (Qbar ⧸ ZQ) := by
    have hmul := Subgroup.card_mul_index Ψ.ker
    have hidx : Ψ.ker.index = Fintype.card (Qbar ⧸ ZQ) := by
      have heq := QuotientGroup.quotientKerEquivOfSurjective Ψ hsurj
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr heq.toEquiv]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx] at hmul
    exact hmul.symm
  have hcard2 : Fintype.card Qbar = Fintype.card ZQ * Fintype.card (Qbar ⧸ ZQ) := by
    have hmul := Subgroup.card_mul_index ZQ
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at hmul
    exact hmul.symm
  have hker_card : Fintype.card Ψ.ker = Fintype.card {h : G // h ∈ commutator G ∧ h ∈ E.EK z} := by
    exact Fintype.card_congr
      { toFun := fun ⟨⟨h, hh⟩, hker'⟩ => ⟨h, hh, (hker ⟨h, hh⟩).mp hker'⟩
        invFun := fun ⟨h, hh, hEK⟩ => ⟨⟨h, hh⟩, (hker ⟨h, hh⟩).mpr hEK⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  simp only [Nat.card_eq_fintype_card]
  rw [← hker_card, hcard1, hcard2]
  ring

/-- **Lemma 5 (`lem:halfcoset`)**:
For fixed `x ∉ E_{J_z}` and any `H`-coset `H * y0` (`H = [G, G]`), at most half of the
elements `y = h * y0` satisfy `I(x, y) ∈ J_z`. -/
theorem half_coset_lemma [Fintype G] [Fintype V] (z x y0 : G) (hx : x ∉ E.EK z) :
    2 * cardSet {h : G | h ∈ commutator G ∧ E.Imem x (h * y0) ∈ E.Jz z} ≤
      Nat.card (commutator G) := by
  classical
  rw [cardSet_eq_card_filter, Nat.card_eq_fintype_card]
  simp only [Set.mem_setOf_eq]
  set SG := Finset.univ.filter (fun h : G => h ∈ commutator G ∧ E.Imem x (h * y0) ∈ E.Jz z)
  set S := Finset.univ.filter (fun h : commutator G => E.Imem x (h.1 * y0) ∈ E.Jz z)
  have hSG_eq : SG.card = S.card := by
    refine Finset.card_bij (fun h hh => ⟨h, (Finset.mem_filter.mp hh).2.1⟩) ?_ ?_ ?_
    · intro h hh
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hh).2.2
    · intro _ _ _ _ heq; exact congrArg Subtype.val heq
    · intro h hh
      exact ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, (Finset.mem_filter.mp hh).2⟩, rfl⟩
  change 2 * SG.card ≤ Fintype.card (commutator G)
  rw [hSG_eq]
  by_cases hSne : S.Nonempty
  · rcases hSne with ⟨h0, hh0⟩
    have hh0' : E.Imem x (h0.1 * y0) ∈ E.Jz z := (Finset.mem_filter.mp hh0).2
    let L0 : Subgroup (commutator G) :=
      { carrier := {k | E.Imem x k.1 ∈ E.Jz z}
        one_mem' := by
          show E.Imem x 1 ∈ E.Jz z
          rw [E.Imem_one_right]; exact (E.Jz z).one_mem
        mul_mem' := fun {a b} ha hb => by
          show E.Imem x (a.1 * b.1) ∈ E.Jz z
          rw [E.Imem_mul_right]
          exact (E.Jz z).mul_mem ha ((E.d_commutator_preserves_Jz z a.2 _).mpr hb)
        inv_mem' := fun {a} ha => by
          show E.Imem x a.1⁻¹ ∈ E.Jz z
          have h1 := E.Imem_mul_right x a.1 a.1⁻¹
          rw [mul_inv_cancel, E.Imem_one_right] at h1
          have hda : E.d a.1 (E.Imem x a.1⁻¹) = (E.Imem x a.1)⁻¹ :=
            eq_inv_of_mul_eq_one_right h1.symm
          rw [← E.d_commutator_preserves_Jz z a.2, hda]
          exact (E.Jz z).inv_mem ha }
    have hL0_ne : L0 ≠ ⊤ := by
      intro htop
      apply hx
      rw [E.mem_EK_iff]
      intro k hk
      have : (⟨k, hk⟩ : commutator G) ∈ L0 := by rw [htop]; trivial
      exact this
    have hS_eq : S = (Finset.univ.filter (fun k : commutator G => k ∈ L0)).image (· * h0) := by
      ext h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hh
        refine ⟨h * h0⁻¹, ?_, _root_.inv_mul_cancel_right h h0⟩
        show E.Imem x (h.1 * h0.1⁻¹) ∈ E.Jz z
        have hmul := E.Imem_mul_right x (h.1 * h0.1⁻¹) (h0.1 * y0)
        rw [show (h.1 * h0.1⁻¹) * (h0.1 * y0) = h.1 * y0 by group] at hmul
        have hright : E.d (h.1 * h0.1⁻¹) (E.Imem x (h0.1 * y0)) ∈ E.Jz z :=
          (E.d_commutator_preserves_Jz z ((commutator G).mul_mem h.2 ((commutator G).inv_mem h0.2)) _).mpr hh0'
        have heq : E.Imem x (h.1 * h0.1⁻¹) =
            E.Imem x (h.1 * y0) * (E.d (h.1 * h0.1⁻¹) (E.Imem x (h0.1 * y0)))⁻¹ := by
          rw [hmul]; group
        rw [heq]
        exact (E.Jz z).mul_mem hh ((E.Jz z).inv_mem hright)
      · rintro ⟨k, hk, rfl⟩
        show E.Imem x ((k.1 * h0.1) * y0) ∈ E.Jz z
        rw [mul_assoc, E.Imem_mul_right]
        exact (E.Jz z).mul_mem hk ((E.d_commutator_preserves_Jz z k.2 _).mpr hh0')
    have hScard : S.card = (Finset.univ.filter (fun k : commutator G => k ∈ L0)).card := by
      rw [hS_eq, Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_right_cancel h)]
    have hex : ∃ g : commutator G, g ∉ L0 := by
      by_contra h; push Not at h; exact hL0_ne (eq_top_iff.mpr fun g _ => h g)
    rcases hex with ⟨g, hg⟩
    set Lf := Finset.univ.filter (fun k : commutator G => k ∈ L0)
    have hdisj : Disjoint Lf (Lf.image (g * ·)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha2 with ⟨b, hb, rfl⟩
      simp only [Lf, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 hb
      have : g = g * b * b⁻¹ := by group
      rw [this] at hg
      exact hg (L0.mul_mem ha1 (L0.inv_mem hb))
    have himg : (Lf.image (g * ·)).card = Lf.card :=
      Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)
    have hle : (Lf ∪ Lf.image (g * ·)).card ≤ Fintype.card (commutator G) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, himg] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

end AffineExtension

end MoufangAssoc
