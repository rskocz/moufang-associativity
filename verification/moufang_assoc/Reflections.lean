import Twelve

/-! # The reflection operation and translation-invariant relations -/

namespace MoufangAssoc.Research
variable {Q : Type*} [MoufangLoop Q]

def reflAt (u t : Q) : Q := (u*t⁻¹)*u

def Symmetry (g : Equiv.Perm Q) : Prop :=
  ∀ u t, g (reflAt u t) = reflAt (g u) (g t)

theorem Symmetry.mul {f g : Equiv.Perm Q} (hf : Symmetry f) (hg : Symmetry g) :
    Symmetry (f*g) := by
  intro u t
  simp only [Equiv.Perm.mul_apply,hg u t,hf (g u) (g t)]

theorem Symmetry.inv {g : Equiv.Perm Q} (hg : Symmetry g) : Symmetry g⁻¹ := by
  intro u t
  apply g.injective
  rw [hg (g⁻¹ u) (g⁻¹ t)]
  simp

theorem left_symmetry (x : Q) : Symmetry (L x) := by
  intro u t
  have refl (a b : Q) : L (reflAt a b) = L a * (L b)⁻¹ * L a := by
    rw [← L_inv,L_bol]; rfl
  have eq : L (x * reflAt u t) = L (reflAt (x*u) (x*t)) := by
    rw [L_mul_eq_P_L_Rinv x, refl, refl, L_mul_eq_P_L_Rinv x u, L_mul_eq_P_L_Rinv x t]
    group
  simpa using DFunLike.congr_fun eq 1

def inversionPerm (Q : Type*) [MoufangLoop Q] : Equiv.Perm Q :=
  ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩

theorem inv_symmetry : Symmetry (inversionPerm Q) := by
  intro a b
  change ((a*b⁻¹)*a)⁻¹ = (a⁻¹*b⁻¹⁻¹)*a⁻¹
  rw [mul_inv_rev,mul_inv_rev,flexible]

theorem right_symmetry (x : Q) : Symmetry (R x) := by
  have eq : R x = inversionPerm Q * (L x⁻¹) * inversionPerm Q := by
    ext t
    change t*x = (x⁻¹*t⁻¹)⁻¹
    simp
  rw [eq]
  exact (inv_symmetry.mul (left_symmetry _)).mul inv_symmetry

theorem inner_symmetry (x y : Q) : Symmetry (Fmap x y) :=
  ((left_symmetry _).inv.mul (left_symmetry _)).mul (left_symmetry _)

theorem reflect_move {g : Equiv.Perm Q} (hg : Symmetry g) {t : Q}
    (h : g t = t) (hi : g t⁻¹ = t⁻¹) : (g 1)*t*(g 1) = t := by
  have he := hg 1 t⁻¹
  simpa [reflAt,hi,h] using he.symm

/-- An equivalence invariant under both translations gives a normal subloop. -/
theorem normal_of_relation (E : Q → Q → Prop)
    (hr : ∀ t, E t t) (hs : ∀ {u v}, E u v → E v u)
    (ht : ∀ {u v w}, E u v → E v w → E u w)
    (hl : ∀ a, ∀ {u v}, E u v → E (a*u) (a*v))
    (hr' : ∀ a, ∀ {u v}, E u v → E (u*a) (v*a)) :
    ∃ N : NormalSubloop Q, ∀ t, t ∈ N ↔ E 1 t := by
  have eq (a b : Q) : E 1 (a*b⁻¹) ↔ E a b :=
    ⟨fun h => by simpa using hs (hr' b h),fun h => by simpa using hr' b⁻¹ (hs h)⟩
  have inv {x : Q} (hx : E 1 x) : E 1 x⁻¹ := by
    simpa using hs (hr' x⁻¹ hx)
  let N : NormalSubloop Q := {
    carrier := {t | E 1 t}
    one_mem' := hr _
    inv_mem' := inv
    trans' := fun ha hb => (eq _ _).mpr (ht ((eq _ _).mp ha) ((eq _ _).mp hb))
    mul_congr' := fun ha hb => (eq _ _).mpr
      (ht (hr' _ ((eq _ _).mp ha)) (hl _ ((eq _ _).mp hb))) }
  exact ⟨N,fun _ => Iff.rfl⟩

/-- Reversed left translations at points inverted by a. -/
theorem reverse_left {a b t : Q} (h : a*t*a = t)
    (h' : a*(b*(a*t))*a = b*(a*t)) : (a*b)*t = b*(a*t) := by
  have ht : t*a⁻¹ = a*t := by simpa using (congrArg (· * a⁻¹) h).symm
  have he := DFunLike.congr_fun (L_mul_eq_P_L_Rinv a b) t
  simp only [Equiv.Perm.mul_apply,L_apply,R_symm_apply,R_apply,ht,← flexible] at he
  exact he.trans h'

end MoufangAssoc.Research
