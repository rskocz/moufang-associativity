import MoufangAssoc.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Equiv.Defs

open scoped commutatorElement

/-!
# Section 2: Nuclear Monoliths (Proposition 2)

This module proves **Proposition 2** of `Moufang-Associativity.tex` completely unconditionally,
with zero external citations (including a self-contained proof of the `p = 2` central-associator
commutator-nuclearity step, replacing the paper's citation to `[NV, Theorem 2.3]`).

Main result:
- `prop_nuclear`: If a finite nonassociative Moufang loop `Q` has a nuclear elementary abelian
  normal subloop `A` (irreducible as an `𝔽_p[G]`-module for the group quotient `G = Q/A`),
  then every proper `S_{x,y}` has size at most `|Q|/2`, hence `assocProb Q ≤ 43/64`,
  and equality forces `8 * |N(Q)| = |Q|`.
-/

namespace MoufangAssoc

/-- Data of a nuclear elementary-abelian extension of a group `G` by an irreducible
`𝔽_p[G]`-module `A` (Section 2 setup). -/
structure NuclearExtension (Q G : Type*) (p : ℕ) (A : Type*)
    [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup A] [Module (ZMod p) A] where
  π : Q → G
  π_mul : ∀ x y, π (x * y) = π x * π y
  π_surj : Function.Surjective π
  ι : A → Q
  ι_zero : ι 0 = 1
  ι_add : ∀ a b, ι (a + b) = ι a * ι b
  ι_inj : Function.Injective ι
  ι_nucleus : ∀ a, ι a ∈ Nucleus Q
  ker_eq : ∀ x y : Q, π x = π y ↔ ∃ a : A, x = ι a * y
  ρ : G →* (A ≃ₗ[ZMod p] A)
  conj_ι : ∀ (x : Q) (a : A), x * ι a = ι (ρ (π x) a) * x
  irred : ∀ W : Submodule (ZMod p) A, (∀ g : G, ∀ a ∈ W, ρ g a ∈ W) → W = ⊥ ∨ W = ⊤

namespace NuclearExtension

variable {Q G : Type*} {p : ℕ} {A : Type*}
variable [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup A] [Module (ZMod p) A]
variable (E : NuclearExtension Q G p A)

theorem π_one : E.π 1 = 1 := by
  have h : E.π 1 * E.π 1 = E.π 1 * 1 := by rw [← E.π_mul, MoufangLoop.one_mul, mul_one]
  exact _root_.mul_left_cancel h

theorem π_inv (x : Q) : E.π x⁻¹ = (E.π x)⁻¹ := by
  apply _root_.mul_left_cancel (a := E.π x)
  rw [← E.π_mul, mul_inv_self, E.π_one, mul_inv_cancel]

theorem π_ι (a : A) : E.π (E.ι a) = 1 := by
  have h := (E.ker_eq (E.ι a) 1).mpr ⟨a, by rw [MoufangLoop.mul_one]⟩
  rw [h, E.π_one]

theorem ι_neg (a : A) : E.ι (-a) = (E.ι a)⁻¹ := by
  apply MoufangAssoc.mul_left_cancel (x := E.ι a)
  rw [← E.ι_add, add_neg_cancel, E.ι_zero, mul_inv_self]

theorem ι_assoc_left (a : A) (x y : Q) : (E.ι a * x) * y = E.ι a * (x * y) :=
  E.ι_nucleus a x y

theorem ι_assoc_mid (x : Q) (a : A) (y : Q) : (x * E.ι a) * y = x * (E.ι a * y) :=
  (mem_nucleus_iff.mp (E.ι_nucleus a) x y).2.1

theorem ι_assoc_right (x y : Q) (a : A) : (x * y) * E.ι a = x * (y * E.ι a) :=
  (mem_nucleus_iff.mp (E.ι_nucleus a) x y).2.2

/-- Left associator on `Q`: `(x * y) * z = ι(αQ x y z) * (x * (y * z))`. -/
noncomputable def αQ (x y z : Q) : A :=
  Classical.choose ((E.ker_eq ((x * y) * z) (x * (y * z))).mp (by
    simp only [E.π_mul, mul_assoc]))

theorem αQ_spec (x y z : Q) : (x * y) * z = E.ι (E.αQ x y z) * (x * (y * z)) :=
  Classical.choose_spec ((E.ker_eq ((x * y) * z) (x * (y * z))).mp (by
    simp only [E.π_mul, mul_assoc]))

theorem αQ_eq_iff (x y z : Q) (a : A) :
    E.αQ x y z = a ↔ (x * y) * z = E.ι a * (x * (y * z)) := by
  constructor
  · rintro rfl; exact E.αQ_spec x y z
  · intro h
    apply E.ι_inj
    apply MoufangAssoc.mul_right_cancel (x := x * (y * z))
    rw [← E.αQ_spec, h]

theorem αQ_mul_ι_left (a : A) (x y z : Q) : E.αQ (E.ι a * x) y z = E.αQ x y z := by
  rw [E.αQ_eq_iff]
  calc ((E.ι a * x) * y) * z
      = (E.ι a * (x * y)) * z := by rw [E.ι_assoc_left]
    _ = E.ι a * ((x * y) * z) := E.ι_assoc_left a (x * y) z
    _ = E.ι a * (E.ι (E.αQ x y z) * (x * (y * z))) := by rw [E.αQ_spec]
    _ = (E.ι a * E.ι (E.αQ x y z)) * (x * (y * z)) := (E.ι_assoc_left _ _ _).symm
    _ = (E.ι (E.αQ x y z) * E.ι a) * (x * (y * z)) := by rw [← E.ι_add, add_comm, E.ι_add]
    _ = E.ι (E.αQ x y z) * (E.ι a * (x * (y * z))) := E.ι_assoc_left _ _ _
    _ = E.ι (E.αQ x y z) * ((E.ι a * x) * (y * z)) := by rw [E.ι_assoc_left]

theorem αQ_mul_ι_mid (a : A) (x y z : Q) : E.αQ x (E.ι a * y) z = E.αQ x y z := by
  rw [E.αQ_eq_iff]
  calc (x * (E.ι a * y)) * z
      = ((x * E.ι a) * y) * z := by rw [E.ι_assoc_mid]
    _ = ((E.ι (E.ρ (E.π x) a) * x) * y) * z := by rw [E.conj_ι]
    _ = E.ι (E.ρ (E.π x) a) * ((x * y) * z) := by rw [E.ι_assoc_left, E.ι_assoc_left]
    _ = E.ι (E.ρ (E.π x) a) * (E.ι (E.αQ x y z) * (x * (y * z))) := by rw [E.αQ_spec]
    _ = E.ι (E.αQ x y z) * (E.ι (E.ρ (E.π x) a) * (x * (y * z))) := by
        rw [← E.ι_assoc_left, ← E.ι_add, add_comm, E.ι_add, E.ι_assoc_left]
    _ = E.ι (E.αQ x y z) * ((E.ι (E.ρ (E.π x) a) * x) * (y * z)) := by rw [E.ι_assoc_left]
    _ = E.ι (E.αQ x y z) * ((x * E.ι a) * (y * z)) := by rw [← E.conj_ι]
    _ = E.ι (E.αQ x y z) * (x * (E.ι a * (y * z))) := by rw [E.ι_assoc_mid]
    _ = E.ι (E.αQ x y z) * (x * ((E.ι a * y) * z)) := by rw [E.ι_assoc_left]

theorem αQ_mul_ι_right (a : A) (x y z : Q) : E.αQ x y (E.ι a * z) = E.αQ x y z := by
  rw [E.αQ_eq_iff]
  have hxy : E.ρ (E.π (x * y)) a = E.ρ (E.π x) (E.ρ (E.π y) a) := by
    rw [E.π_mul, map_mul]; rfl
  calc (x * y) * (E.ι a * z)
      = ((x * y) * E.ι a) * z := (E.ι_assoc_mid (x * y) a z).symm
    _ = (E.ι (E.ρ (E.π (x * y)) a) * (x * y)) * z := by rw [E.conj_ι]
    _ = E.ι (E.ρ (E.π (x * y)) a) * ((x * y) * z) := E.ι_assoc_left _ _ _
    _ = E.ι (E.ρ (E.π (x * y)) a) * (E.ι (E.αQ x y z) * (x * (y * z))) := by rw [E.αQ_spec]
    _ = E.ι (E.αQ x y z) * (E.ι (E.ρ (E.π x) (E.ρ (E.π y) a)) * (x * (y * z))) := by
        rw [hxy, ← E.ι_assoc_left, ← E.ι_add, add_comm, E.ι_add, E.ι_assoc_left]
    _ = E.ι (E.αQ x y z) * ((E.ι (E.ρ (E.π x) (E.ρ (E.π y) a)) * x) * (y * z)) := by
        rw [E.ι_assoc_left]
    _ = E.ι (E.αQ x y z) * ((x * E.ι (E.ρ (E.π y) a)) * (y * z)) := by rw [← E.conj_ι]
    _ = E.ι (E.αQ x y z) * (x * (E.ι (E.ρ (E.π y) a) * (y * z))) := by rw [E.ι_assoc_mid]
    _ = E.ι (E.αQ x y z) * (x * ((E.ι (E.ρ (E.π y) a) * y) * z)) := by rw [E.ι_assoc_left]
    _ = E.ι (E.αQ x y z) * (x * ((y * E.ι a) * z)) := by rw [← E.conj_ι]
    _ = E.ι (E.αQ x y z) * (x * (y * (E.ι a * z))) := by rw [E.ι_assoc_mid]

/-- Lift an element of `G` to `Q`. -/
noncomputable def lift (g : G) : Q := Classical.choose (E.π_surj g)

theorem π_lift (g : G) : E.π (E.lift g) = g := Classical.choose_spec (E.π_surj g)

/-- The descended associator `α : G → G → G → A`. -/
noncomputable def α (g h k : G) : A := E.αQ (E.lift g) (E.lift h) (E.lift k)

theorem αQ_eq_α (x y z : Q) : E.αQ x y z = E.α (E.π x) (E.π y) (E.π z) := by
  unfold α
  rcases (E.ker_eq x (E.lift (E.π x))).mp (by rw [E.π_lift]) with ⟨a, ha⟩
  rcases (E.ker_eq y (E.lift (E.π y))).mp (by rw [E.π_lift]) with ⟨b, hb⟩
  rcases (E.ker_eq z (E.lift (E.π z))).mp (by rw [E.π_lift]) with ⟨c, hc⟩
  conv_lhs => rw [ha, hb, hc]
  rw [E.αQ_mul_ι_left, E.αQ_mul_ι_mid, E.αQ_mul_ι_right]

theorem α_spec (x y z : Q) :
    (x * y) * z = E.ι (E.α (E.π x) (E.π y) (E.π z)) * (x * (y * z)) := by
  rw [← E.αQ_eq_α]; exact E.αQ_spec x y z

theorem α_eq_zero_iff_assoc (x y z : Q) :
    E.α (E.π x) (E.π y) (E.π z) = 0 ↔ Assoc x y z := by
  rw [← E.αQ_eq_α, E.αQ_eq_iff, E.ι_zero, MoufangLoop.one_mul]
  rfl

@[simp] theorem α_one_left (h k : G) : E.α 1 h k = 0 := by
  rw [← E.π_one, ← E.π_lift h, ← E.π_lift k, E.α_eq_zero_iff_assoc]
  exact assoc_one_left _ _

@[simp] theorem α_one_mid (g k : G) : E.α g 1 k = 0 := by
  rw [← E.π_lift g, ← E.π_one, ← E.π_lift k, E.α_eq_zero_iff_assoc]
  exact assoc_one_mid _ _

@[simp] theorem α_one_right (g h : G) : E.α g h 1 = 0 := by
  rw [← E.π_lift g, ← E.π_lift h, ← E.π_one, E.α_eq_zero_iff_assoc]
  exact assoc_one_right _ _

@[simp] theorem α_self_left (g h : G) : E.α g g h = 0 := by
  rw [← E.π_lift g, ← E.π_lift h, E.α_eq_zero_iff_assoc]
  exact assoc_self_left _ _

@[simp] theorem α_self_right (g h : G) : E.α g h h = 0 := by
  rw [← E.π_lift g, ← E.π_lift h, E.α_eq_zero_iff_assoc]
  exact assoc_self_right _ _

@[simp] theorem α_self_outer (g h : G) : E.α g h g = 0 := by
  rw [← E.π_lift g, ← E.π_lift h, E.α_eq_zero_iff_assoc]
  exact assoc_self_outer _ _

/-- Equation `eq:nuc-pentagon`:
`α(x,y,z) + α(x,yz,t) + ρ(x) α(y,z,t) = α(xy,z,t) + α(x,y,zt)`. -/
theorem α_pentagon (g h k m : G) :
    E.α g h k + E.α g (h * k) m + E.ρ g (E.α h k m) =
      E.α (g * h) k m + E.α g h (k * m) := by
  set x := E.lift g
  set y := E.lift h
  set z := E.lift k
  set t := E.lift m
  have hg : E.π x = g := E.π_lift g
  have hh : E.π y = h := E.π_lift h
  have hk : E.π z = k := E.π_lift k
  have hm : E.π t = m := E.π_lift m
  have lhs_eq : ((x * y) * z) * t =
      E.ι (E.α g h k + E.α g (h * k) m + E.ρ g (E.α h k m)) * (x * (y * (z * t))) := by
    calc ((x * y) * z) * t
        = (E.ι (E.α g h k) * (x * (y * z))) * t := by rw [E.α_spec x y z, hg, hh, hk]
      _ = E.ι (E.α g h k) * ((x * (y * z)) * t) := E.ι_assoc_left _ _ _
      _ = E.ι (E.α g h k) * (E.ι (E.α g (h * k) m) * (x * ((y * z) * t))) := by
          rw [E.α_spec x (y * z) t, hg, E.π_mul, hh, hk, hm]
      _ = E.ι (E.α g h k) * (E.ι (E.α g (h * k) m) *
            (x * (E.ι (E.α h k m) * (y * (z * t))))) := by
          rw [E.α_spec y z t, hh, hk, hm]
      _ = E.ι (E.α g h k) * (E.ι (E.α g (h * k) m) *
            ((x * E.ι (E.α h k m)) * (y * (z * t)))) := by rw [E.ι_assoc_mid]
      _ = E.ι (E.α g h k) * (E.ι (E.α g (h * k) m) *
            (E.ι (E.ρ g (E.α h k m)) * (x * (y * (z * t))))) := by
          rw [E.conj_ι x, hg, E.ι_assoc_left]
      _ = E.ι (E.α g h k + E.α g (h * k) m + E.ρ g (E.α h k m)) * (x * (y * (z * t))) := by
          rw [← E.ι_assoc_left, ← E.ι_add, ← E.ι_assoc_left, ← E.ι_add, add_assoc]
  have rhs_eq : ((x * y) * z) * t =
      E.ι (E.α (g * h) k m + E.α g h (k * m)) * (x * (y * (z * t))) := by
    calc ((x * y) * z) * t
        = E.ι (E.α (g * h) k m) * ((x * y) * (z * t)) := by
          rw [E.α_spec (x * y) z t, E.π_mul, hg, hh, hk, hm]
      _ = E.ι (E.α (g * h) k m) * (E.ι (E.α g h (k * m)) * (x * (y * (z * t)))) := by
          rw [E.α_spec x y (z * t), hg, hh, E.π_mul, hk, hm]
      _ = E.ι (E.α (g * h) k m + E.α g h (k * m)) * (x * (y * (z * t))) := by
          rw [← E.ι_assoc_left, ← E.ι_add]
  apply E.ι_inj
  apply MoufangAssoc.mul_right_cancel (x := x * (y * (z * t)))
  rw [← lhs_eq, rhs_eq]

/-- The defect function `f_{a,b}(t) = ρ(a*b)⁻¹ (α a b t)`. -/
noncomputable def defect (a b t : G) : A := (E.ρ (a * b))⁻¹ (E.α a b t)

theorem Fmap_eq_ι_defect (x y t : Q) :
    Fmap x y t = E.ι (-E.defect (E.π x) (E.π y) (E.π t)) * t := by
  apply MoufangAssoc.mul_left_cancel (x := x * y)
  have hL : (x * y) * Fmap x y t = x * (y * t) := by
    simp only [Fmap, Equiv.Perm.mul_apply, L_apply, L_symm_apply, mul_inv_cancel_left]
  rw [hL, ← E.ι_assoc_mid (x * y), E.conj_ι (x * y), E.π_mul]
  have hρ : E.ρ (E.π x * E.π y) (-E.defect (E.π x) (E.π y) (E.π t)) =
      -E.α (E.π x) (E.π y) (E.π t) := by
    unfold defect
    rw [map_neg]
    congr 1
    exact (E.ρ (E.π x * E.π y)).apply_symm_apply _
  rw [hρ, E.ι_assoc_left, E.α_spec x y t, ← E.ι_assoc_left, ← E.ι_add,
      neg_add_cancel, E.ι_zero, MoufangLoop.one_mul]

/-- Equation `eq:nuc-coboundary`:
`α(u, v, (b*a)*(a*b)⁻¹) = f(u*v) - f(u) - ρ(u) f(v)`. -/
theorem defect_coboundary (a b u v : G) :
    E.α u v ((b * a) * (a * b)⁻¹) =
      E.defect a b (u * v) - E.defect a b u - E.ρ u (E.defect a b v) := by
  set x := E.lift a
  set y := E.lift b
  set U := E.lift u
  set V := E.lift v
  set C := compC x y
  have ha : E.π x = a := E.π_lift a
  have hb : E.π y = b := E.π_lift b
  have hu : E.π U = u := E.π_lift u
  have hv : E.π V = v := E.π_lift v
  have hc : E.π C = (b * a) * (a * b)⁻¹ := by
    simp [C, compC, E.π_mul, E.π_inv, ha, hb]
  have hps := pseudo_mul x y U V
  rw [E.Fmap_eq_ι_defect x y U, E.Fmap_eq_ι_defect x y V, E.Fmap_eq_ι_defect x y (U * V)] at hps
  rw [ha, hb, hu, hv, E.π_mul, hu, hv] at hps
  have hlhs : (E.ι (-E.defect a b u) * U) * ((E.ι (-E.defect a b v) * V) * C) =
      E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * (U * (V * C)) := by
    calc (E.ι (-E.defect a b u) * U) * ((E.ι (-E.defect a b v) * V) * C)
        = E.ι (-E.defect a b u) * (U * (E.ι (-E.defect a b v) * (V * C))) := by
          rw [E.ι_assoc_left, E.ι_assoc_left]
      _ = E.ι (-E.defect a b u) * ((U * E.ι (-E.defect a b v)) * (V * C)) := by
          rw [E.ι_assoc_mid]
      _ = E.ι (-E.defect a b u) * (E.ι (E.ρ u (-E.defect a b v)) * (U * (V * C))) := by
          rw [E.conj_ι U, hu, E.ι_assoc_left]
      _ = E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * (U * (V * C)) := by
          rw [← E.ι_assoc_left, ← E.ι_add]
  have hrhs : (E.ι (-E.defect a b (u * v)) * (U * V)) * C =
      E.ι (-E.defect a b (u * v) + E.α u v ((b * a) * (a * b)⁻¹)) * (U * (V * C)) := by
    rw [E.ι_assoc_left, E.α_spec U V C, hu, hv, hc, ← E.ι_assoc_left, ← E.ι_add]
  rw [hlhs, hrhs] at hps
  have heq := E.ι_inj (MoufangAssoc.mul_right_cancel hps)
  rw [map_neg] at heq
  apply sub_eq_zero.mp
  have h0 : (-E.defect a b u + -E.ρ u (E.defect a b v)) -
      (-E.defect a b (u * v) + E.α u v ((b * a) * (a * b)⁻¹)) = 0 := sub_eq_zero.mpr heq
  rw [← neg_eq_zero, ← h0]
  abel

/-- Equation `eq:nuc-sandwich`:
`f(u*v*u) = f(u) + ρ(u*v)(f(u)) + ρ(u)(f(v))`. -/
theorem defect_sandwich (a b u v : G) :
    E.defect a b (u * v * u) =
      E.defect a b u + E.ρ (u * v) (E.defect a b u) + E.ρ u (E.defect a b v) := by
  set x := E.lift a
  set y := E.lift b
  set U := E.lift u
  set V := E.lift v
  have ha : E.π x = a := E.π_lift a
  have hb : E.π y = b := E.π_lift b
  have hu : E.π U = u := E.π_lift u
  have hv : E.π V = v := E.π_lift v
  have hsw := F_sandwich x y U V
  rw [E.Fmap_eq_ι_defect x y ((U * V) * U), E.Fmap_eq_ι_defect x y U,
      E.Fmap_eq_ι_defect x y V] at hsw
  rw [ha, hb, E.π_mul, E.π_mul, hu, hv] at hsw
  have hUV : (E.ι (-E.defect a b u) * U) * (E.ι (-E.defect a b v) * V) =
      E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * (U * V) := by
    calc (E.ι (-E.defect a b u) * U) * (E.ι (-E.defect a b v) * V)
        = E.ι (-E.defect a b u) * (U * (E.ι (-E.defect a b v) * V)) := E.ι_assoc_left _ _ _
      _ = E.ι (-E.defect a b u) * ((U * E.ι (-E.defect a b v)) * V) := by rw [E.ι_assoc_mid]
      _ = E.ι (-E.defect a b u) * (E.ι (E.ρ u (-E.defect a b v)) * (U * V)) := by
          rw [E.conj_ι U, hu, E.ι_assoc_left]
      _ = E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * (U * V) := by
          rw [← E.ι_assoc_left, ← E.ι_add]
  have hrhs : ((E.ι (-E.defect a b u) * U) * (E.ι (-E.defect a b v) * V)) *
      (E.ι (-E.defect a b u) * U) =
      E.ι (-E.defect a b u + E.ρ u (-E.defect a b v) + E.ρ (u * v) (-E.defect a b u)) *
        ((U * V) * U) := by
    rw [hUV]
    calc (E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * (U * V)) * (E.ι (-E.defect a b u) * U)
        = E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * ((U * V) * (E.ι (-E.defect a b u) * U)) :=
          E.ι_assoc_left _ _ _
      _ = E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) * (((U * V) * E.ι (-E.defect a b u)) * U) := by
          rw [E.ι_assoc_mid]
      _ = E.ι (-E.defect a b u + E.ρ u (-E.defect a b v)) *
            (E.ι (E.ρ (u * v) (-E.defect a b u)) * ((U * V) * U)) := by
          rw [E.conj_ι (U * V), E.π_mul, hu, hv, E.ι_assoc_left]
      _ = E.ι (-E.defect a b u + E.ρ u (-E.defect a b v) + E.ρ (u * v) (-E.defect a b u)) *
            ((U * V) * U) := by
          rw [← E.ι_assoc_left, ← E.ι_add]
  rw [hrhs] at hsw
  have heq := E.ι_inj (MoufangAssoc.mul_right_cancel hsw)
  simp only [map_neg] at heq
  have hneg := congrArg Neg.neg heq
  simp only [neg_add, neg_neg] at hneg
  rw [hneg]
  abel

/-- Additivity in the last argument for simple commutators:
`α(u, v, t * c) = α(u, v, t) + α(u, v, c)` for `c = (b*a)*(a*b)⁻¹`. -/
theorem α_mul_simple_comm (u v t a b : G) :
    E.α u v (t * ((b * a) * (a * b)⁻¹)) = E.α u v t + E.α u v ((b * a) * (a * b)⁻¹) := by
  set c := (b * a) * (a * b)⁻¹
  have hpent := E.α_pentagon u v t c
  have h1 := E.defect_coboundary a b u v
  have h2 := E.defect_coboundary a b (u * v) t
  have h3 := E.defect_coboundary a b v t
  have h4 := E.defect_coboundary a b u (v * t)
  have hcocycle : E.α u v c + E.α (u * v) t c = E.ρ u (E.α v t c) + E.α u (v * t) c := by
    rw [h1, h2, h3, h4]
    have hρuv : E.ρ (u * v) (E.defect a b t) = E.ρ u (E.ρ v (E.defect a b t)) := by
      rw [map_mul]; rfl
    rw [map_sub, map_sub, mul_assoc, hρuv]
    abel
  apply sub_eq_zero.mp
  have h0 : (E.α u v t + E.α u (v * t) c + E.ρ u (E.α v t c)) -
      (E.α (u * v) t c + E.α u v (t * c)) = 0 := sub_eq_zero.mpr hpent
  have h0' : (E.α u v c + E.α (u * v) t c) - (E.ρ u (E.α v t c) + E.α u (v * t) c) = 0 :=
    sub_eq_zero.mpr hcocycle
  have hcomb : ((E.α u v c + E.α (u * v) t c) - (E.ρ u (E.α v t c) + E.α u (v * t) c)) +
      ((E.α u v t + E.α u (v * t) c + E.ρ u (E.α v t c)) - (E.α (u * v) t c + E.α u v (t * c))) = 0 := by
    rw [h0, h0', add_zero]
  rw [← neg_eq_zero, ← hcomb]
  abel

/-- Additivity in the last argument for all `k ∈ commutator G`:
`α(u, v, t * k) = α(u, v, t) + α(u, v, k)`. -/
theorem α_mul_commutator (u v : G) :
    ∀ k ∈ commutator G, ∀ t : G, E.α u v (t * k) = E.α u v t + E.α u v k := by
  intro k hk
  refine Subgroup.closure_induction (p := fun k _ => ∀ t : G, E.α u v (t * k) = E.α u v t + E.α u v k)
    ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨b, _, a, _, rfl⟩ t
    have hcomm : ⁅b, a⁆ = (b * a) * (a * b)⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    rw [hcomm]
    exact E.α_mul_simple_comm u v t a b
  · intro t; simp
  · intro k1 k2 _ _ ih1 ih2 t
    rw [← mul_assoc, ih2 (t * k1), ih1 t, ih2 k1, add_assoc]
  · intro k1 _ ih1 t
    have h1 := ih1 (t * k1⁻¹)
    rw [mul_assoc, inv_mul_cancel, mul_one] at h1
    have h0 := ih1 k1⁻¹
    rw [inv_mul_cancel, E.α_one_right] at h0
    have hinv : E.α u v k1⁻¹ = -E.α u v k1 := eq_neg_of_add_eq_zero_left h0.symm
    rw [hinv, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h1.symm

theorem defect_mul_commutator (a b : G) {k : G} (hk : k ∈ commutator G) (t : G) :
    E.defect a b (t * k) = E.defect a b t + E.defect a b k := by
  unfold defect
  rw [E.α_mul_commutator a b k hk t, map_add]

/-- When `ρ = 1` (central associators), `α` is alternating (in particular `α(u, v, w) = -α(v, u, w)`). -/
theorem α_skew_of_trivial_ρ (hρ : ∀ g : G, E.ρ g = 1) :
    ∀ u v w : G, E.α u v w = -E.α v u w := by
  have hρ_apply : ∀ (g : G) (x : A), E.ρ g x = x := fun g x => by rw [hρ g]; rfl
  have hdef_eq : ∀ (a b t : G), E.defect a b t = E.α a b t := by
    intro a b t; unfold defect; rw [hρ (a * b), _root_.inv_one]; rfl
  have hI1 : ∀ x y z : G, E.α (x * y) z x = E.α x y z := by
    intro x y z
    set X := E.lift x; set Y := E.lift y; set Z := E.lift z
    have hX : E.π X = x := E.π_lift x
    have hY : E.π Y = y := E.π_lift y
    have hZ : E.π Z = z := E.π_lift z
    have h1 : ((X * Y) * Z) * X = E.ι (E.α x y z) * ((X * (Y * Z)) * X) := by
      rw [E.α_spec X Y Z, hX, hY, hZ, E.ι_assoc_left]
    have h2 : ((X * Y) * Z) * X = E.ι (E.α (x * y) z x) * ((X * (Y * Z)) * X) := by
      rw [E.α_spec (X * Y) Z X, E.π_mul, hX, hY, hZ, MoufangLoop.moufang]
    exact E.ι_inj (MoufangAssoc.mul_right_cancel (h2.symm.trans h1))
  have hinv_r : ∀ x y z : G, E.α x y z⁻¹ = -E.α x y z := by
    intro x y z
    set X := E.lift x; set Y := E.lift y; set Z := E.lift z
    have hX : E.π X = x := E.π_lift x
    have hY : E.π Y = y := E.π_lift y
    have hZ : E.π Z = z := E.π_lift z
    have hF := Fmap_inv X Y Z
    rw [E.Fmap_eq_ι_defect X Y Z⁻¹, E.Fmap_eq_ι_defect X Y Z] at hF
    rw [hdef_eq, hdef_eq, E.π_inv, hX, hY, hZ] at hF
    rw [MoufangAssoc.mul_inv_rev, ← E.ι_neg, neg_neg, E.conj_ι Z⁻¹, hρ_apply] at hF
    have heq := E.ι_inj (MoufangAssoc.mul_right_cancel hF)
    exact neg_eq_iff_eq_neg.mp heq
  have hpent1 : ∀ x y z : G, E.α x⁻¹ (x * y) z = -E.α x y z := by
    intro x y z
    have hp := E.α_pentagon x⁻¹ x y z
    simp only [hρ_apply, inv_mul_cancel, E.α_one_left, zero_add] at hp
    have h1 : E.α x⁻¹ x y = 0 := by
      have hx := E.α_eq_zero_iff_assoc (E.lift x)⁻¹ (E.lift x) (E.lift y)
      rw [E.π_inv, E.π_lift, E.π_lift] at hx
      exact hx.mpr (by simp [Assoc])
    have h2 : E.α x⁻¹ x (y * z) = 0 := by
      have hx := E.α_eq_zero_iff_assoc (E.lift x)⁻¹ (E.lift x) (E.lift (y * z))
      rw [E.π_inv, E.π_lift, E.π_lift] at hx
      exact hx.mpr (by simp [Assoc])
    rw [h1, h2, zero_add] at hp
    exact eq_neg_of_add_eq_zero_left hp
  have hcyc : ∀ x y z : G, E.α y z x = E.α x y z := by
    intro x y z
    have h1 := hI1 x⁻¹ (x * y) z
    rw [inv_mul_cancel_left] at h1
    rw [hinv_r, hpent1] at h1
    exact neg_inj.mp h1
  have hrev : ∀ x y z : G, E.α z⁻¹ y⁻¹ x⁻¹ = E.α x y z := by
    intro x y z
    set X := E.lift x; set Y := E.lift y; set Z := E.lift z
    have hX : E.π X = x := E.π_lift x
    have hY : E.π Y = y := E.π_lift y
    have hZ : E.π Z = z := E.π_lift z
    have hsp := congrArg Inv.inv (E.α_spec X Y Z)
    rw [hX, hY, hZ] at hsp
    simp only [MoufangAssoc.mul_inv_rev, ← E.ι_neg] at hsp
    rw [E.conj_ι ((Z⁻¹ * Y⁻¹) * X⁻¹), hρ_apply] at hsp
    have hsp2 := E.α_spec Z⁻¹ Y⁻¹ X⁻¹
    rw [E.π_inv, E.π_inv, E.π_inv, hX, hY, hZ] at hsp2
    rw [hsp2, ← E.ι_assoc_left, ← E.ι_add] at hsp
    have h0 : E.ι (0 : A) * (Z⁻¹ * (Y⁻¹ * X⁻¹)) =
        E.ι (-E.α x y z + E.α z⁻¹ y⁻¹ x⁻¹) * (Z⁻¹ * (Y⁻¹ * X⁻¹)) := by
      rw [E.ι_zero, MoufangLoop.one_mul]; exact hsp
    have heq := E.ι_inj (MoufangAssoc.mul_right_cancel h0)
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact heq.symm)
  intro u v w
  have hinv_l : ∀ x y z : G, E.α x⁻¹ y z = -E.α x y z := fun x y z => by
    rw [← hcyc, hinv_r, hcyc]
  have hinv_m : ∀ x y z : G, E.α x y⁻¹ z = -E.α x y z := fun x y z => by
    rw [← hcyc, ← hcyc, hinv_r, hcyc, hcyc]
  calc E.α u v w
      = E.α w⁻¹ v⁻¹ u⁻¹ := (hrev u v w).symm
    _ = -E.α w v u := by rw [hinv_l, hinv_m, hinv_r]; abel
    _ = -E.α v u w := by rw [hcyc w v u]

/-- Self-contained proof of the `p = 2` central-associator commutator-nuclearity step
(replacing `[NV, Theorem 2.3]`): if `ρ = 1` and `p = 2`, then `α(u, v, [a, b]) = 0`. -/
theorem α_comm_eq_zero_of_trivial_ρ_two (hρ : ∀ g : G, E.ρ g = 1) (hp2 : p = 2)
    (u v a b : G) :
    E.α u v ((b * a) * (a * b)⁻¹) = 0 := by
  have hρ_apply : ∀ (g : G) (x : A), E.ρ g x = x := fun g x => by rw [hρ g]; rfl
  have hdef_eq : ∀ (x y t : G), E.defect x y t = E.α x y t := by
    intro x y t; unfold defect; rw [hρ (x * y), _root_.inv_one]; rfl
  have htwo : ∀ x : A, x + x = 0 := by
    intro x
    have h2 : (2 : ZMod p) = 0 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ZMod.natCast_eq_zero_iff, hp2]
    calc x + x = (2 : ZMod p) • x := (two_smul (ZMod p) x).symm
      _ = 0 := by rw [h2, zero_smul]
  have hskew := E.α_skew_of_trivial_ρ hρ
  set x := b⁻¹
  set y := a⁻¹
  have hc1 := E.defect_coboundary u v x y
  have hc2 := E.defect_coboundary u v y x
  simp only [hdef_eq, hρ_apply] at hc1 hc2
  have hsub : E.α x y ((v * u) * (u * v)⁻¹) - E.α y x ((v * u) * (u * v)⁻¹) =
      E.α u v (x * y) - E.α u v (y * x) := by
    rw [hc1, hc2]; abel
  have hlhs : E.α x y ((v * u) * (u * v)⁻¹) - E.α y x ((v * u) * (u * v)⁻¹) = 0 := by
    rw [hskew y x, sub_neg_eq_add, htwo]
  set k := (b * a) * (a * b)⁻¹
  have hxy : x * y = (y * x) * k := by simp [x, y, k, mul_assoc]
  have hk_mem : k ∈ commutator G := by
    have : k = ⁅b, a⁆ := by simp [k, commutatorElement_def, mul_assoc]
    rw [this]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a)
  rw [hxy, E.α_mul_commutator u v k hk_mem (y * x), add_sub_cancel_left] at hsub
  rw [hlhs] at hsub
  exact hsub.symm

/-- Helper: if `H` is a proper subgroup of a finite group `G`, then `2 * |H| ≤ |G|`. -/
private theorem two_mul_card_subgroup_le [Fintype G] {H : Subgroup G} (hH : H ≠ ⊤) :
    2 * cardSet (H : Set G) ≤ Fintype.card G := by
  classical
  rw [cardSet_eq_card_filter]
  have hne : ∃ g : G, g ∉ H := by
    by_contra h
    push Not at h
    exact hH (eq_top_iff.mpr fun g _ => h g)
  rcases hne with ⟨g, hg⟩
  set Hfin := Finset.univ.filter (fun x : G => x ∈ (H : Set G))
  have hdisj : Disjoint Hfin (Hfin.image (g * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨h, hh, rfl⟩
    simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hx1 hh
    have : g = g * h * h⁻¹ := by group
    rw [this] at hg
    exact hg (H.mul_mem hx1 (H.inv_mem hh))
  have himg : (Hfin.image (g * ·)).card = Hfin.card :=
    Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)
  have hle : (Hfin ∪ Hfin.image (g * ·)).card ≤ Fintype.card G := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, himg] at hle
  omega

/-- Helper: for any nonzero homomorphism `f : G → A` (`f(uv) = f(u) + f(v)`),
its zero set has size at most `|G|/2`. -/
private theorem two_mul_card_zero_of_hom [Fintype G] (f : G → A)
    (hadd : ∀ u v, f (u * v) = f u + f v) (hne : ∃ u, f u ≠ 0) :
    2 * cardSet {t : G | f t = 0} ≤ Fintype.card G := by
  have hone : f 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    have h' : 0 + f 1 = f 1 + f 1 := by rw [zero_add]; exact h
    exact (add_right_cancel h').symm
  let H : Subgroup G :=
    { carrier := {t | f t = 0}
      mul_mem' := fun {a b} ha hb => by
        show f (a * b) = 0
        have ha' : f a = 0 := ha
        have hb' : f b = 0 := hb
        rw [hadd, ha', hb', add_zero]
      one_mem' := hone
      inv_mem' := fun {a} ha => by
        show f a⁻¹ = 0
        have ha' : f a = 0 := ha
        have h := hadd a a⁻¹
        rw [mul_inv_cancel, hone, ha', zero_add] at h
        exact h.symm }
  have hne_top : H ≠ ⊤ := by
    intro htop
    rcases hne with ⟨u, hu⟩
    have : u ∈ H := by rw [htop]; trivial
    exact hu this
  exact two_mul_card_subgroup_le hne_top

/-- **Core Section 2 theorem**: for any fixed `a, b ∈ G`, if `f(t) = defect a b t` is not identically
zero, then its zero set `S = {t : f t = 0}` has size at most `|G|/2`. -/
theorem defect_zero_le_half [Fintype G] (a b : G) (hne : ∃ t : G, E.defect a b t ≠ 0) :
    2 * cardSet {t : G | E.defect a b t = 0} ≤ Fintype.card G := by
  classical
  set f : G → A := E.defect a b
  set S : Set G := {t | f t = 0}
  by_contra hgt
  push Not at hgt
  have hf1 : f 1 = 0 := by simp [f, defect]
  have hfK : ∀ (t : G), ∀ k ∈ commutator G, f (t * k) = f t + f k :=
    fun t k hk => E.defect_mul_commutator a b hk t
  -- Step 1: f vanishes identically on K = commutator G
  have hfK_zero : ∀ k ∈ commutator G, f k = 0 := by
    by_contra hk_ne
    push Not at hk_ne
    rcases hk_ne with ⟨k0, hk0, hfk0⟩
    set Sfin := Finset.univ.filter (fun t : G => t ∈ S)
    have hdisj : Disjoint Sfin (Sfin.image (· * k0)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨t, ht, rfl⟩
      have hx1' : f (t * k0) = 0 := (Finset.mem_filter.mp hx1).2
      have ht' : f t = 0 := (Finset.mem_filter.mp ht).2
      rw [hfK t k0 hk0, ht', zero_add] at hx1'
      exact hfk0 hx1'
    have himg : (Sfin.image (· * k0)).card = Sfin.card :=
      Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_right_cancel h)
    have hle : (Sfin ∪ Sfin.image (· * k0)).card ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, himg] at hle
    have hcardS : cardSet S = Sfin.card := cardSet_eq_card_filter S
    omega
  -- Hence f is invariant under multiplication by K = commutator G
  have hf_comm_inv : ∀ (t : G), ∀ k ∈ commutator G, f (t * k) = f t := by
    intro t k hk
    rw [hfK t k hk, hfK_zero k hk, add_zero]
  have hf_comm : ∀ u v : G, f (u * v) = f (v * u) := by
    intro u v
    have h : u * v = (v * u) * ⁅u⁻¹, v⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [h]
    exact hf_comm_inv (v * u) _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  -- Step 2: ρ(K) = 1
  have hρK : ∀ k ∈ commutator G, E.ρ k = 1 := by
    let W : Submodule (ZMod p) A :=
      { carrier := {x | ∀ k ∈ commutator G, E.ρ k x = x}
        add_mem' := fun hx hy k hk => by simp [hx k hk, hy k hk]
        zero_mem' := fun k _ => by simp
        smul_mem' := fun c x hx k hk => by simp [hx k hk] }
    have hW_inv : ∀ g : G, ∀ x ∈ W, E.ρ g x ∈ W := by
      intro g x hx k hk
      have hconj : g⁻¹ * k * g ∈ commutator G := by
        have hnorm : (commutator G).Normal := inferInstance
        have := hnorm.conj_mem k hk g⁻¹
        simpa [mul_assoc] using this
      have h1 := hx (g⁻¹ * k * g) hconj
      calc E.ρ k (E.ρ g x)
          = E.ρ g ((E.ρ g)⁻¹ (E.ρ k (E.ρ g x))) := ((E.ρ g).apply_symm_apply _).symm
        _ = E.ρ g (E.ρ (g⁻¹ * k * g) x) := by
            simp only [map_mul, map_inv]; rfl
        _ = E.ρ g x := by rw [h1]
    have hW_ne_bot : W ≠ ⊥ := by
      rcases hne with ⟨t0, ht0⟩
      intro hbot
      have ht0_mem : f t0 ∈ W := by
        intro k hk
        have hsw := E.defect_sandwich a b k t0
        change f (k * t0 * k) = f k + E.ρ (k * t0) (f k) + E.ρ k (f t0) at hsw
        rw [hfK_zero k hk, map_zero, zero_add, zero_add] at hsw
        have hktk : f (k * t0 * k) = f t0 := by
          rw [hf_comm_inv (k * t0) k hk, hf_comm k t0, hf_comm_inv t0 k hk]
        rw [hktk] at hsw
        exact hsw.symm
      rw [hbot] at ht0_mem
      exact ht0 ht0_mem
    have hW_top : W = ⊤ := (E.irred W hW_inv).resolve_left hW_ne_bot
    intro k hk
    ext x
    have hx : x ∈ W := by rw [hW_top]; trivial
    exact hx k hk
  -- Therefore the image of ρ is abelian!
  have hρ_comm : ∀ g h : G, E.ρ g * E.ρ h = E.ρ h * E.ρ g := by
    intro g h
    have h1 : g * h = (h * g) * ⁅g⁻¹, h⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    calc E.ρ g * E.ρ h = E.ρ (g * h) := (map_mul E.ρ g h).symm
      _ = E.ρ ((h * g) * ⁅g⁻¹, h⁻¹⁆) := by rw [h1]
      _ = E.ρ (h * g) * E.ρ ⁅g⁻¹, h⁻¹⁆ := map_mul E.ρ _ _
      _ = E.ρ h * E.ρ g := by
        rw [hρK _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)),
            mul_one, map_mul]
  -- Hence for any g with ρ g ≠ 1, the fixed space ker(I - ρ g) is 0!
  have hfix_zero : ∀ g : G, E.ρ g ≠ 1 → ∀ x : A, E.ρ g x = x → x = 0 := by
    intro g hg
    let W : Submodule (ZMod p) A :=
      { carrier := {x | E.ρ g x = x}
        add_mem' := fun {a b} hx hy => by
          show E.ρ g (a + b) = a + b
          have hx' : E.ρ g a = a := hx
          have hy' : E.ρ g b = b := hy
          rw [map_add, hx', hy']
        zero_mem' := by show E.ρ g 0 = 0; exact map_zero _
        smul_mem' := fun c {x} hx => by
          show E.ρ g (c • x) = c • x
          have hx' : E.ρ g x = x := hx
          rw [map_smul, hx'] }
    have hW_inv : ∀ h : G, ∀ x ∈ W, E.ρ h x ∈ W := by
      intro h x hx
      show E.ρ g (E.ρ h x) = E.ρ h x
      have hx' : E.ρ g x = x := hx
      have hc := hρ_comm g h
      calc E.ρ g (E.ρ h x) = (E.ρ g * E.ρ h) x := rfl
        _ = (E.ρ h * E.ρ g) x := by rw [hc]
        _ = E.ρ h (E.ρ g x) := rfl
        _ = E.ρ h x := by rw [hx']
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      apply hg
      ext x
      have : x ∈ W := by rw [htop]; trivial
      exact this
    have hW_bot : W = ⊥ := (E.irred W hW_inv).resolve_right hW_ne_top
    intro x hx
    have : x ∈ W := hx
    rw [hW_bot] at this
    exact this
  -- Equation eq:nuc-compare:
  have hcompare : ∀ u v : G,
      (f u - E.ρ (u * v) (f u)) - E.ρ v (f u - E.ρ (u * v) (f u)) =
      (f v - E.ρ (u * v) (f v)) - E.ρ u (f v - E.ρ (u * v) (f v)) := by
    intro u v
    have hfv2 : ∀ w : G, f (w * w) = f w + E.ρ w (f w) := by
      intro w
      have h := E.defect_sandwich a b w 1
      change f (w * 1 * w) = f w + E.ρ (w * 1) (f w) + E.ρ w (f 1) at h
      simpa [hf1] using h
    have h1 := E.defect_sandwich a b u (v * v)
    change f (u * (v * v) * u) = f u + E.ρ (u * (v * v)) (f u) + E.ρ u (f (v * v)) at h1
    have h2 := E.defect_sandwich a b v (u * u)
    change f (v * (u * u) * v) = f v + E.ρ (v * (u * u)) (f v) + E.ρ v (f (u * u)) at h2
    have heq_arg : f (u * (v * v) * u) = f (v * (u * u) * v) := by
      calc f (u * (v * v) * u)
          = f (u * (u * (v * v))) := hf_comm (u * (v * v)) u
        _ = f (u * u * (v * v)) := by rw [mul_assoc]
        _ = f (v * v * (u * u)) := hf_comm (u * u) (v * v)
        _ = f (v * (v * (u * u))) := by rw [mul_assoc]
        _ = f (v * (u * u) * v) := hf_comm v (v * (u * u))
    rw [heq_arg, hfv2 v] at h1
    rw [hfv2 u] at h2
    have h12 := h1.symm.trans h2
    have hρ1 : E.ρ (u * (v * v)) (f u) = E.ρ v (E.ρ (u * v) (f u)) := by
      have : E.ρ (u * (v * v)) = E.ρ v * E.ρ (u * v) := by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, hρ_comm u v, mul_assoc, hρ_comm u v]
      rw [this]; rfl
    have hρ2 : E.ρ (v * (u * u)) (f v) = E.ρ u (E.ρ (u * v) (f v)) := by
      have : E.ρ (v * (u * u)) = E.ρ u * E.ρ (u * v) := by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, hρ_comm v u, mul_assoc, hρ_comm v u]
      rw [this]; rfl
    have hρuv_u : E.ρ (u * v) (f u) = E.ρ v (E.ρ u (f u)) := by
      rw [map_mul, hρ_comm u v]; rfl
    have hρuv_v : E.ρ (u * v) (f v) = E.ρ u (E.ρ v (f v)) := by
      rw [map_mul]; rfl
    rw [hρ1, map_add, ← hρuv_v] at h12
    rw [hρ2, map_add, ← hρuv_u] at h12
    simp only [map_sub]
    apply sub_eq_zero.mp
    have hdiff : (f u + E.ρ v (E.ρ (u * v) (f u)) + (E.ρ u (f v) + E.ρ (u * v) (f v))) -
        (f v + E.ρ u (E.ρ (u * v) (f v)) + (E.ρ v (f u) + E.ρ (u * v) (f u))) = 0 :=
      sub_eq_zero.mpr h12
    rw [← hdiff]
    abel
  -- Case split on whether ρ is nontrivial or trivial!
  by_cases hρ_triv : ∀ g : G, E.ρ g = 1
  · have hρ_apply : ∀ (g : G) (x : A), E.ρ g x = x := fun g x => by rw [hρ_triv g]; rfl
    by_cases hp2 : p = 2
    · -- Case 3: p = 2, ρ = 1. Unconditional via α_comm_eq_zero_of_trivial_ρ_two!
      have hf_add : ∀ u v : G, f (u * v) = f u + f v := by
        intro u v
        have hcb := E.defect_coboundary a b u v
        rw [E.α_comm_eq_zero_of_trivial_ρ_two hρ_triv hp2 u v a b, hρ_apply] at hcb
        change 0 = f (u * v) - f u - f v at hcb
        have := congrArg (· + f u + f v) hcb
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
      have hle : 2 * cardSet S ≤ Fintype.card G := two_mul_card_zero_of_hom f hf_add hne
      omega
    · -- Case 2: p odd, ρ = 1
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hp_le := Nat.le_of_dvd (by norm_num) hdiv
        have hp_ge := (Fact.out : p.Prime).two_le
        omega
      have hf_add : ∀ u v : G, f (u * v) = f u + f v := by
        intro u v
        have hfv2 : ∀ w : G, f (w * w) = (2 : ZMod p) • f w := by
          intro w
          have h := E.defect_sandwich a b w 1
          change f (w * 1 * w) = f w + E.ρ (w * 1) (f w) + E.ρ w (f 1) at h
          rw [mul_one, hf1, hρ_apply, hρ_apply, add_zero, ← two_smul (ZMod p)] at h
          exact h
        have h1 := E.defect_sandwich a b u (v * v)
        change f (u * (v * v) * u) = f u + E.ρ (u * (v * v)) (f u) + E.ρ u (f (v * v)) at h1
        rw [hρ_apply, hρ_apply, hfv2 v, ← two_smul (ZMod p)] at h1
        have heq2 : f ((u * v) * (u * v)) = f (u * (v * v) * u) := by
          have hcomm : (u * v) * (u * v) = (u * (v * v) * u) * ⁅u⁻¹, v⁻¹⁆ := by
            simp only [commutatorElement_def]; group
          rw [hcomm]
          exact hf_comm_inv (u * (v * v) * u) ⁅u⁻¹, v⁻¹⁆
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        have h2eq : (2 : ZMod p) • f (u * v) = (2 : ZMod p) • (f u + f v) := by
          rw [← hfv2 (u * v), heq2, h1, smul_add]
        have hinv := congrArg ((2 : ZMod p)⁻¹ • ·) h2eq
        simpa [smul_smul, inv_mul_cancel₀ h2ne] using hinv
      have hle : 2 * cardSet S ≤ Fintype.card G := two_mul_card_zero_of_hom f hf_add hne
      omega
  · -- Case 1: ρ is nontrivial
    push Not at hρ_triv
    have hker_ne : E.ρ.ker ≠ ⊤ := by
      intro htop
      rcases hρ_triv with ⟨g0, hg0⟩
      have : g0 ∈ E.ρ.ker := by rw [htop]; trivial
      exact hg0 this
    have hker_le : 2 * cardSet (E.ρ.ker : Set G) ≤ Fintype.card G :=
      two_mul_card_subgroup_le hker_ne
    have hex_v : ∃ v : G, f v = 0 ∧ E.ρ v ≠ 1 := by
      by_contra h
      push Not at h
      have hsub : S ⊆ (E.ρ.ker : Set G) := fun v hv => h v hv
      have hle_card : cardSet S ≤ cardSet (E.ρ.ker : Set G) := by
        rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
        exact Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hsub hx)
      omega
    rcases hex_v with ⟨v, hfv, hρv⟩
    have hρuv_one : ∀ u : G, f u ≠ 0 → E.ρ (u * v) = 1 := by
      intro u hfu
      have hc := hcompare u v
      rw [hfv, map_zero, sub_zero, map_zero, sub_zero] at hc
      have h1 : E.ρ v (f u - E.ρ (u * v) (f u)) = f u - E.ρ (u * v) (f u) :=
        (sub_eq_zero.mp hc).symm
      have h2 : f u - E.ρ (u * v) (f u) = 0 := hfix_zero v hρv _ h1
      have h3 : E.ρ (u * v) (f u) = f u := (sub_eq_zero.mp h2).symm
      by_contra hne_uv
      exact hfu (hfix_zero (u * v) hne_uv _ h3)
    rcases hne with ⟨u0, hfu0⟩
    have hρu0v : E.ρ (u0 * v) = 1 := hρuv_one u0 hfu0
    have hfu' : f (v * u0 * v) ≠ 0 := by
      have hsw := E.defect_sandwich a b v u0
      change f (v * u0 * v) = f v + E.ρ (v * u0) (f v) + E.ρ v (f u0) at hsw
      rw [hfv, map_zero, zero_add, zero_add] at hsw
      rw [hsw]
      intro h0
      exact hfu0 ((E.ρ v).injective (by rw [h0, map_zero]))
    have hρu'v : E.ρ (v * u0 * v * v) = 1 := hρuv_one (v * u0 * v) hfu'
    have hρv2 : E.ρ v * E.ρ v = 1 := by
      have h1 : E.ρ (v * u0 * v * v) = E.ρ (u0 * v) * (E.ρ v * E.ρ v) := by
        simp only [map_mul]
        rw [hρ_comm v u0, mul_assoc, mul_assoc]
      rw [h1, hρu0v, one_mul] at hρu'v
      exact hρu'v
    have hρv_neg : ∀ x : A, E.ρ v x = -x := by
      intro x
      have hfix : E.ρ v (x + E.ρ v x) = x + E.ρ v x := by
        rw [map_add]
        have hvv : E.ρ v (E.ρ v x) = x := by
          change (E.ρ v * E.ρ v) x = x; rw [hρv2]; rfl
        rw [hvv, add_comm]
      have h0 := hfix_zero v hρv _ hfix
      exact eq_neg_of_add_eq_zero_right h0
    set w := u0 * v⁻¹
    have hρw : E.ρ w = 1 := by
      have h1 : E.ρ w = E.ρ (u0 * v) * (E.ρ v * E.ρ v)⁻¹ := by
        simp only [w, map_mul, map_inv]
        group
      rw [h1, hρu0v, hρv2, _root_.inv_one, mul_one]
    have hfw : f w = 0 := by
      by_contra hfw_ne
      have h1 := hρuv_one w hfw_ne
      rw [map_mul, hρw, one_mul] at h1
      exact hρv h1
    have hway1 : f (u0 * v * u0) = f u0 + f u0 := by
      have hsw := E.defect_sandwich a b u0 v
      change f (u0 * v * u0) = f u0 + E.ρ (u0 * v) (f u0) + E.ρ u0 (f v) at hsw
      have h1 : E.ρ (u0 * v) (f u0) = f u0 := by rw [hρu0v]; rfl
      rw [h1, hfv, map_zero, add_zero] at hsw
      exact hsw
    have hfv3 : f (v * v * v) = 0 := by
      have hsw := E.defect_sandwich a b v v
      change f (v * v * v) = f v + E.ρ (v * v) (f v) + E.ρ v (f v) at hsw
      rw [hfv, map_zero, map_zero, add_zero, add_zero] at hsw
      exact hsw
    have hfwv3w : f (w * (v * v * v) * w) = 0 := by
      have hsw := E.defect_sandwich a b w (v * v * v)
      change f (w * (v * v * v) * w) = f w + E.ρ (w * (v * v * v)) (f w) + E.ρ w (f (v * v * v)) at hsw
      rw [hfw, map_zero, hfv3, map_zero, add_zero, add_zero] at hsw
      exact hsw
    have hway2 : f (u0 * v * u0) = f (w * (v * v * v) * w) := by
      have hrel : u0 * v * u0 = (w * (v * v * v) * w) * ⁅w⁻¹, v⁻¹⁆ := by
        simp only [w, commutatorElement_def]; group
      rw [hrel]
      exact hf_comm_inv _ _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    rw [hway2, hfwv3w] at hway1
    have hfix_u0 : E.ρ v (f u0) = f u0 := by
      rw [hρv_neg]
      exact (eq_neg_of_add_eq_zero_left hway1.symm).symm
    exact hfu0 (hfix_zero v hρv _ hfix_u0)

/-- **Proposition 2 (`prop:nuclear`)**:
In a finite nonassociative Moufang loop `Q` with a nuclear elementary abelian monolith `A`
(irreducible under `G = Q/A`), every proper `S_{x,y}` has size at most `|Q|/2`, so
`assocProb Q ≤ 43/64` and equality forces `8 * |N(Q)| = |Q|`. -/
theorem prop_nuclear (E : NuclearExtension Q G p A) [Fintype Q] [Fintype G]
    (hnonassoc : ¬ IsAssociative Q) :
    (∀ x y : Q, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) ≤ Fintype.card Q) ∧
    assocProb Q ≤ 43 / 64 ∧
    (assocProb Q = 43 / 64 → 8 * cardSet (Nucleus Q) = Fintype.card Q) := by
  classical
  set K := Finset.univ.filter (fun k : Q => E.π k = 1)
  have hfiber : ∀ g : G, (Finset.univ.filter (fun z : Q => E.π z = g)).card = K.card := by
    intro g
    rcases E.π_surj g with ⟨z0, rfl⟩
    have hbij : Finset.univ.filter (fun z : Q => E.π z = E.π z0) = K.image (z0 * ·) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, K]
      constructor
      · intro hz
        refine ⟨z0⁻¹ * z, ?_, mul_inv_cancel_left z0 z⟩
        rw [E.π_mul, E.π_inv, hz, inv_mul_cancel]
      · rintro ⟨k, hk, rfl⟩
        rw [E.π_mul, hk, mul_one]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => MoufangAssoc.mul_left_cancel h)]
  have hcard_Q : Fintype.card Q = K.card * Fintype.card G := by
    have h' : (∑ g : G, (Finset.univ.filter (fun z : Q => E.π z = g)).card) = Fintype.card Q := by
      rw [← Finset.card_biUnion]
      · congr 1; ext z; simp
      · intro g1 _ g2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← h']
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hhalf : ∀ x y : Q, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) ≤ Fintype.card Q := by
    intro x y hSne
    set a := E.π x
    set b := E.π y
    have hmem_iff : ∀ z : Q, z ∈ S_xy x y ↔ E.defect a b (E.π z) = 0 := by
      intro z
      change Assoc x y z ↔ (E.ρ (a * b))⁻¹ (E.α a b (E.π z)) = 0
      rw [← E.α_eq_zero_iff_assoc x y z]
      exact ⟨fun h => by rw [h, map_zero],
             fun h => (E.ρ (a * b))⁻¹.injective (by rw [h, map_zero])⟩
    have hne : ∃ t : G, E.defect a b t ≠ 0 := by
      by_contra h
      push Not at h
      apply hSne
      ext z
      simp only [Set.mem_univ, iff_true, hmem_iff]
      exact h (E.π z)
    have hG_half := E.defect_zero_le_half a b hne
    set SG := Finset.univ.filter (fun t : G => E.defect a b t = 0)
    have hcard_S : cardSet (S_xy x y) = K.card * SG.card := by
      rw [cardSet_eq_card_filter]
      have hdecomp : (Finset.univ.filter (fun z : Q => z ∈ S_xy x y)).card =
          ∑ g ∈ SG, (Finset.univ.filter (fun z : Q => E.π z = g)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, SG]
          constructor
          · intro hz; exact ⟨E.π z, (hmem_iff z).mp hz, rfl⟩
          · rintro ⟨g, hg, rfl⟩; exact (hmem_iff z).mpr hg
        · intro g1 _ g2 _ hne'
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne' (h1.symm.trans h2)
      rw [hdecomp]
      simp_rw [hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
    have hSG_le : 2 * SG.card ≤ Fintype.card G := by
      have hEq : cardSet {t : G | E.defect a b t = 0} = SG.card := cardSet_eq_card_filter _
      omega
    rw [hcard_S, hcard_Q]
    calc 2 * (K.card * SG.card) = K.card * (2 * SG.card) := by ring
      _ ≤ K.card * Fintype.card G := Nat.mul_le_mul_left _ hSG_le
  have hmain := half_size_counting hnonassoc hhalf
  exact ⟨hhalf, hmain.1, hmain.2⟩

end NuclearExtension

end MoufangAssoc
